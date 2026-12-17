import os

# Mask tables for values 1..8 (bit v-1): popcount, bits above the lowest
# set bit, bits below the highest set bit, and the value of a lone bit.
POP = tuple(bin(i).count('1') for i in range(256))
GT = [0] * 256
LT = [0] * 256
VAL = [0] * 256
for _i in range(1, 256):
    GT[_i] = 255 & ~((_i & -_i) * 2 - 1)
    LT[_i] = (1 << (_i.bit_length() - 1)) - 1
    VAL[_i] = _i.bit_length()
GT = tuple(GT)
LT = tuple(LT)
VAL = tuple(VAL)

TAB = {}


def tables(n):
    t = TAB.get(n)
    if t is None:
        rows = [tuple(range(r * n, r * n + n)) for r in range(n)]
        cols = [tuple(range(c, n * n, n)) for c in range(n)]
        peers = [rows[r][:c] + rows[r][c + 1:] +
                 cols[c][:r] + cols[c][r + 1:]
                 for r in range(n) for c in range(n)]
        t = (peers, rows + cols,
             [r for r in range(n) for c in range(n)],
             [n + c for r in range(n) for c in range(n)])
        TAB[n] = t
    return t


def solve_one(n, givens, pairs):
    m = n * n
    full = (1 << n) - 1
    peers, units, rowu, colu = tables(n)
    greater = [None] * m
    smaller = [None] * m
    degree = [0] * m
    for a, b in pairs:
        g = greater[a]
        if g is None:
            greater[a] = [b]
        else:
            g.append(b)
        s = smaller[b]
        if s is None:
            smaller[b] = [a]
        else:
            s.append(a)
        degree[a] += 1
        degree[b] += 1
    buckets = [[] for _ in range(max(degree, default=0) + 1)]
    for i in range(m):
        buckets[degree[i]].append(i)
    order = [i for bucket in reversed(buckets) for i in bucket]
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
    dom = [(1 << (g - 1)) if g else
           full & ~((1 << (l - 1)) - 1) & ((1 << h) - 1)
           for g, l, h in zip(givens, lo, hi)]

    def propagate(dom, queue):
        peers_l = peers
        units_l = units
        greater_l = greater
        smaller_l = smaller
        rowu_l = rowu
        colu_l = colu
        full_l = full
        append = queue.append
        pop = queue.pop
        gt_tab = GT
        lt_tab = LT
        inqueue = [0] * m
        for c in queue:
            inqueue[c] = 1
        done = [0] * m  # singletons already fully propagated here
        dirty = [0] * (2 * n)
        while True:
            while queue:
                c = pop()
                inqueue[c] = 0
                d = dom[c]
                if not d:
                    return False
                if d & (d - 1) == 0:
                    if done[c]:
                        continue
                    done[c] = 1
                    nd = ~d
                    for p in peers_l[c]:
                        dp = dom[p]
                        if dp & d:
                            v = dp & nd
                            if not v:
                                return False
                            dom[p] = v
                            if not inqueue[p]:
                                inqueue[p] = 1
                                append(p)
                dirty[rowu_l[c]] = 1
                dirty[colu_l[c]] = 1
                g = greater_l[c]
                if g:
                    gt = gt_tab[d] & full_l
                    for x in g:
                        dx = dom[x]
                        v = dx & gt
                        if v != dx:
                            if not v:
                                return False
                            dom[x] = v
                            if not inqueue[x]:
                                inqueue[x] = 1
                                append(x)
                s = smaller_l[c]
                if s:
                    lt = lt_tab[d]
                    for x in s:
                        dx = dom[x]
                        v = dx & lt
                        if v != dx:
                            if not v:
                                return False
                            dom[x] = v
                            if not inqueue[x]:
                                inqueue[x] = 1
                                append(x)
            found = False
            for ui in range(2 * n):
                if not dirty[ui]:
                    continue
                dirty[ui] = 0
                once = 0
                twice = 0
                for c in units_l[ui]:
                    d = dom[c]
                    twice |= once & d
                    once |= d
                    if twice == full_l:
                        break
                if once != full_l:
                    return False
                singles = once & ~twice
                if singles:
                    for c in units_l[ui]:
                        hit = dom[c] & singles
                        if hit and dom[c] != hit:
                            if hit & (hit - 1):
                                return False
                            dom[c] = hit
                            dirty[rowu_l[c]] = 1
                            dirty[colu_l[c]] = 1
                            if not inqueue[c]:
                                inqueue[c] = 1
                                append(c)
                            found = True
            if not found and not queue:
                return True

    def search(dom):
        pop_tab = POP
        best = -1
        best_size = n + 1
        for c in order:
            size = pop_tab[dom[c]]
            if 1 < size < best_size:
                best = c
                best_size = size
                if size == 2:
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

    seed = [i for i in range(m) if givens[i]]
    for a, b in pairs:
        seed.append(a)
        seed.append(b)
    if not propagate(dom, seed):
        return [0] * m
    return [VAL[d] for d in search(dom)]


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
            for v in grid[r * n:(r + 1) * n]:
                out.append(48 + v)
                out.append(32)
            out[-1] = 10
    return bytes(out)


def main():
    in_dir = os.environ.get('MAKEFUN_INPUT_DIR') or '/input'
    out_dir = os.environ.get('MAKEFUN_OUTPUT_DIR') or '/output'
    try:
        names = [x for x in os.listdir(in_dir) if x.endswith('.in')]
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
