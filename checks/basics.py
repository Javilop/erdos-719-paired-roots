"""Direct validation and exact reference calculations for small graphs."""
from itertools import combinations


class Invalid(ValueError):
    """Invalid input, hypothesis or certificate."""


def need(test, message):
    if not test:
        raise Invalid(message)


def graph(edges):
    return frozenset(frozenset(e) for e in edges)


def adjacency(rows, points=()):
    result = {v: set() for v in points}
    for e in rows:
        need(len(e) == 2, "non-edge")
        x, y = sorted(e)
        result.setdefault(x, set()).add(y)
        result.setdefault(y, set()).add(x)
    return result


def induced(rows, points):
    return frozenset(e for e in rows if e <= points)


def high_graph(rows):
    a = adjacency(rows)
    high = {v for v in a if len(a[v]) >= 3}
    flexible = {v for v in high if a[v] - high}
    return high, flexible, adjacency(induced(rows, high), high)


def valid(rows, matching, cover, allowance=0, full=False):
    """Check the final result without any root or coloring information."""
    need(matching <= rows, "foreign edge")
    need(len(set().union(*matching)) == 2*len(matching), "not a matching")
    need(cover <= set().union(*rows), "foreign payment")
    need(all(e & cover for e in (rows if full else rows - matching)), "unpaid")
    need(len(cover) <= len(matching) + allowance, "over budget")


def subsets(points):
    for k in range(len(points)+1):
        for part in combinations(sorted(points), k):
            yield frozenset(part)


def exact(rows):
    """Enumerate vertex sets and use a separate matching recurrence."""
    a = adjacency(rows)
    memo = {}

    def matching(points):
        if not points:
            return 0
        if points not in memo:
            v = min(points)
            other = points - {v}
            best = matching(other)
            for w in a[v] & other:
                best = max(best, 1 + matching(other - {w}))
            memo[points] = best
        return memo[points]

    all_points = frozenset(a)
    weak = len(a)
    strong = len(a)
    for c in subsets(a):
        unpaid = induced(rows, all_points - c)
        if not unpaid:
            strong = min(strong, len(c) - matching(all_points))
        support = set().union(*unpaid)
        if len(support) == 2 * len(unpaid):
            weak = min(weak, len(c) - len(unpaid) - matching(all_points - support))
    return weak, strong


def groups_ok(h, groups, removed, z_set=frozenset(), pairs=()):
    """Direct search for a forbidden simple odd cycle. Small inputs only."""
    for x in h.keys() - removed:
        stack = [(x, {x})]
        while stack:
            y, seen = stack.pop()
            if any(g <= seen for g in groups):
                continue
            if (seen & z_set) and any(p <= seen for p in pairs):
                continue
            if len(seen) % 2 == 1 and x in h[y]:
                return False
            for z in h[y] - removed - seen:
                if x < z:
                    stack.append((z, seen | {z}))
    return True


def components(a):
    unvisited = set(a)
    while unvisited:
        stack = [min(unvisited)]
        part = set(stack)
        while stack:
            for v in a[stack.pop()] - part:
                part.add(v)
                stack.append(v)
        yield part
        unvisited -= part
