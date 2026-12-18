"""Ordinary vertex covers in the two residual graphs, and lifting."""
from collections import deque
from itertools import combinations
from basics import adjacency, components, induced, need, valid


def bipartite(a):
    left, right = set(), set()
    for part in components(a):
        v = min(part)
        left.add(v)
        stack = [v]
        while stack:
            x = stack.pop()
            same, other = (left, right) if x in left else (right, left)
            need(not (a[x] & same), "odd cycle left")
            for y in sorted(a[x] - other):
                other.add(y)
                stack.append(y)

    # Grow alternating forests from all exposed left vertices.
    mate = {}
    while True:
        parent = {u: None for u in left - mate.keys()}
        todo = deque(sorted(parent))
        end = None
        while todo and end is None:
            x = todo.popleft()
            for y in sorted(a[x]):
                if y in parent:
                    continue
                parent[y] = x
                if y not in mate:
                    end = y
                    break
                parent[mate[y]] = y
                todo.append(mate[y])
        if end is None:
            cover = (left - parent.keys()) | (right & parent.keys())
            return {frozenset((u, mate[u])) for u in left & mate.keys()}, cover
        while end is not None:
            x = parent[end]
            mate[x], mate[end] = end, x
            end = parent[x]


def residual(rows, deletions):
    a = adjacency(rows)
    drop = set(deletions) & a.keys()
    work = induced(rows, a.keys() - drop)
    m, c = set(), set(drop)
    while True:
        a = adjacency(work)
        v = min((v for v in a if len(a[v]) == 1), default=None)
        if v is None:
            break
        w, = a[v]
        m.add(frozenset((v, w)))
        c.add(w)
        work = induced(work, a.keys() - {v, w})
    p, q = bipartite(a)
    m.update(p)
    c.update(q)
    valid(rows, m, c, len(drop), full=True)
    return m, c


def lift(family, core, matching, cover):
    """Return a full local payment and the remaining system."""
    k = len(core) + 2
    need(bool(core) and all(len(r) == k for r in family), "bad core or size")
    link = frozenset(r - core for r in family if core <= r)
    need(bool(link), "empty link")
    valid(link, matching, cover)
    p = {core | e for e in matching}
    c = {core | {x} for x in cover}
    c.update(r - {x} for x in core for r in p)
    rest = {r for r in family if not any(f <= r for f in c)}
    need(p <= family and len(c) <= (k-1)*len(p), "bad lift")
    need(all(len(x & y) < k-1 for x, y in combinations(p, 2)), "lift collision")
    need(all(not core <= x for x in rest), "core survived")
    need(all(len(x & y) < k-1 for x in rest for y in p), "surviving collision")
    return p, c, rest
