"""Futoshiki solver: bitmask domains, queue propagation, MRV search.

Each cell holds a bitmask of the values it can still take (bit v-1 for
value v).  Propagation is driven by a work queue of cells whose domain
shrank: a settled cell removes its value from its row and column, and
every inequality trims the smaller cell below the larger cell's largest
remaining value and the larger cell above the smaller cell's smallest.
When the queue drains, rows and columns are scanned for hidden singles
(a value that fits in only one cell of the unit).  Search branches on
the undecided cell with the fewest values left, most constrained first.
"""
import os

# Peers (same row or column) and units (rows and columns) per grid size.
PEERS = {}
UNITS = {}
for _n in range(4, 9):
    _peers = []
    for _r in range(_n):
        for _c in range(_n):
            _peers.append(tuple(
                [_r * _n + _k for _k in range(_n) if _k != _c] +
                [_k * _n + _c for _k in range(_n) if _k != _r]))
    PEERS[_n] = _peers
    UNITS[_n] = (
        [tuple(_r * _n + _k for _k in range(_n)) for _r in range(_n)] +
        [tuple(_k * _n + _c for _k in range(_n)) for _c in range(_n)])
ROW_OF = {n: [i // n for i in range(n * n)] for n in range(4, 9)}
COL_OF = {n: [i % n for i in range(n * n)] for n in range(4, 9)}


def solve_one(n, givens, pairs):
    """Return the solved grid as a flat list of values, row by row."""
    m = n * n
    full = (1 << n) - 1
    peers = PEERS[n]
    units = UNITS[n]
    greater = [[] for _ in range(m)]   # cells that must exceed this one
    smaller = [[] for _ in range(m)]   # cells that must stay below this one
    degree = [0] * m
    for a, b in pairs:
        greater[a].append(b)
        smaller[b].append(a)
        degree[a] += 1
        degree[b] += 1

    # Chain bounds: a cell below a chain of k inequalities is at most
    # n - k, and above a chain of k it is at least k + 1.
    lo = [1] * m
    hi = [n] * m
    for _ in range(n):
        changed = False
        for a, b in pairs:
            if lo[b] < lo[a] + 1:
                lo[b] = lo[a] + 1
                changed = True
            if hi[a] > hi[b] - 1:
                hi[a] = hi[b] - 1
                changed = True
        if not changed:
            break

    dom = [0] * m
    for i in range(m):
        g = givens[i]
        if g:
            dom[i] = 1 << (g - 1)
        else:
            dom[i] = full & ~((1 << (lo[i] - 1)) - 1) & ((1 << hi[i]) - 1)

    row_of = ROW_OF[n]
    col_of = COL_OF[n]

    def propagate(dom, queue):
        inqueue = bytearray(m)
        for c in queue:
            inqueue[c] = 1
        # Rows and columns that changed since their last hidden-single
        # scan; only those need rescanning.
        dirty = bytearray(2 * n)
        for i in range(2 * n):
            dirty[i] = 1
        while True:
            while queue:
                c = queue.pop()
                inqueue[c] = 0
                d = dom[c]
                if not d:
                    return False
                dirty[row_of[c]] = 1
                dirty[n + col_of[c]] = 1
                if d & (d - 1) == 0:
                    nd = ~d
                    for p in peers[c]:
                        if dom[p] & d:
                            v = dom[p] & nd
                            if not v:
                                return False
                            dom[p] = v
                            if not inqueue[p]:
                                inqueue[p] = 1
                                queue.append(p)
                # Inequalities: neighbours above c must exceed c's
                # smallest value; neighbours below must stay under
                # c's largest value.
                gt = full & ~((1 << (d & -d).bit_length()) - 1)
                for g in greater[c]:
                    v = dom[g] & gt
                    if v != dom[g]:
                        if not v:
                            return False
                        dom[g] = v
                        if not inqueue[g]:
                            inqueue[g] = 1
                            queue.append(g)
                lt = (1 << (d.bit_length() - 1)) - 1
                for s in smaller[c]:
                    v = dom[s] & lt
                    if v != dom[s]:
                        if not v:
                            return False
                        dom[s] = v
                        if not inqueue[s]:
                            inqueue[s] = 1
                            queue.append(s)
            # Hidden singles: a value that fits in one cell of a unit
            # belongs to that cell.  `once` collects the values seen in
            # the unit and `twice` those seen in at least two cells, so
            # once & ~twice is exactly the hidden singles.
            found = False
            for ui in range(2 * n):
                if not dirty[ui]:
                    continue
                dirty[ui] = 0
                unit = units[ui]
                once = 0
                twice = 0
                for c in unit:
                    d = dom[c]
                    twice |= once & d
                    once |= d
                if once != full:
                    return False
                singles = once & ~twice
                if singles:
                    for c in unit:
                        hit = dom[c] & singles
                        if hit and dom[c] != hit:
                            if hit & (hit - 1):
                                return False
                            dom[c] = hit
                            dirty[row_of[c]] = 1
                            dirty[n + col_of[c]] = 1
                            if not inqueue[c]:
                                inqueue[c] = 1
                                queue.append(c)
                            found = True
            if not found and not queue:
                return True

    def search(dom):
        # Branch on the undecided cell with the fewest values left;
        # break ties towards the cell in the most inequalities.
        best = -1
        best_size = n + 1
        best_degree = -1
        for c in range(m):
            size = dom[c].bit_count()
            if 1 < size < best_size or (
                    size == best_size and degree[c] > best_degree):
                best = c
                best_size = size
                best_degree = degree[c]
                if size == 2 and degree[c] >= 3:
                    break
        if best < 0:
            return dom
        d = dom[best]
        while d:
            bit = d & -d
            d ^= bit
            child = dom[:]
            child[best] = bit
            if propagate(child, [best]):
                solved = search(child)
                if solved is not None:
                    return solved
        return None

    # Only givens and inequality endpoints can shrink anything first;
    # every other cell is queued when its domain actually changes.
    seed = [i for i in range(m) if givens[i]]
    for a, b in pairs:
        seed.append(a)
        seed.append(b)
    if not propagate(dom, seed):
        return [0] * m
    solved = search(dom)
    return [d.bit_length() for d in solved]


def run(data):
    nums = list(map(int, data.split()))
    pos = 1
    out = []
    for _ in range(nums[0]):
        n, k = nums[pos], nums[pos + 1]
        pos += 2
        givens = nums[pos:pos + n * n]
        pos += n * n
        pairs = []
        for _ in range(k):
            r1, c1, r2, c2 = nums[pos:pos + 4]
            pos += 4
            pairs.append((r1 * n + c1, r2 * n + c2))
        grid = solve_one(n, givens, pairs)
        for r in range(n):
            out.append(' '.join(map(str, grid[r * n:(r + 1) * n])))
    return ('\n'.join(out) + '\n').encode()


def main():
    in_dir = os.environ.get('MAKEFUN_INPUT_DIR') or '/input'
    out_dir = os.environ.get('MAKEFUN_OUTPUT_DIR') or '/output'
    try:
        names = [name for name in os.listdir(in_dir)
                 if name.endswith('.in')]
    except OSError:
        names = []
    if names:
        name = names[0]
        with open(os.path.join(in_dir, name), 'rb') as f:
            data = f.read()
        with open(os.path.join(out_dir, name[:-3] + '.out'), 'wb') as f:
            f.write(run(data))
    else:
        import sys
        sys.stdout.buffer.write(run(sys.stdin.buffer.read()))


if __name__ == '__main__':
    main()
