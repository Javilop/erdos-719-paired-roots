"""Direct tests of the paired roots construction and its link lift."""
from collections import Counter
from itertools import combinations, product

from basics import (Invalid, components, exact, graph, high_graph, need,
                    subsets, valid)
from construct import plan
from transfer import lift


def certificate(rows):
    """Use one triple per odd cycle if the high graph has maximum degree two.

    Beyond that class, delete all branching vertices before taking cycles.
    A vertex of high degree that had three high neighbors may be rigid.
    The cycles left here have vertices of original high-graph degree two.
    """
    _, flex, h = high_graph(rows)
    branch = {v for v in h if len(h[v]) >= 3}
    reduced = {v: h[v] - branch for v in h.keys() - branch}
    groups = []
    for part in components(reduced):
        if len(part) % 2 and all(len(reduced[v]) == 2 for v in part):
            groups.append(frozenset(sorted(part)[:3]))
    return groups, branch - flex, branch & flex


def labelled():
    total, stats = Counter(), Counter()
    pairs = list(combinations(range(6), 2))
    for sample in subsets(pairs):
        rows = graph(sample)
        groups, x, y = certificate(rows)
        m, c = plan(rows, groups, x, y, stats=stats)
        weak, strong = exact(rows)
        need(weak <= len(c)-len(m) <= len(x)+len(y)//2, "wrong gap")
        need(weak <= strong, "wrong exact bounds")
        total["cases"] += 1
        total["degree"] += int(not x and not y)
        total["zero"] += int(len(x)+len(y)//2 == 0)
        total["sharp"] += int(weak == len(x)+len(y)//2)
    need(total["cases"] == 2**15, "missing a labelled graph")
    print("order 6, exact comparisons:", total["cases"])
    print("high graph of maximum degree at most two:", total["degree"])
    print("zero allowance:", total["zero"], "sharp allowance:", total["sharp"])
    print("local exchanges:", stats["swaps"], "unserved:", stats["unserved"])


def lifting():
    checked = Counter()
    for k in (3, 4):
        for data in subsets(list(combinations(range(5), k))):
            family = graph(data)
            for core in combinations(range(5), k-2):
                core = frozenset(core)
                rows = frozenset(r - core for r in family if core <= r)
                if not rows:
                    continue
                groups, x, y = certificate(rows)
                if x or y:
                    continue
                m, c = plan(rows, groups)
                _, _, rest = lift(family, core, m, c)
                checked[k] += 1
                checked["residue"] += bool(rest)
    need((checked[3], checked[4]) == (4960, 280), "incomplete link list")
    print("three-set links:", checked[3], "four-set links:", checked[4])
    print("nonempty residuals:", checked["residue"])


def pairings(points):
    if not points:
        yield ()
        return
    a = min(points)
    for b in sorted(points - {a}):
        for rest in pairings(points - {a, b}):
            yield ((a, b),) + rest


def rim(cycle):
    return list(zip(cycle, cycle[1:] + cycle[:1]))


def twin_cycles():
    groups = [{0, 1, 2}, {5, 6, 7}]
    fixed = rim(list(range(5))) + rim(list(range(5, 10)))
    fixed.extend([(3, 10), (4, 10), (8, 11), (9, 11)])
    total, stats = 0, Counter()
    for pairing in pairings(groups[0] | groups[1]):
        for lengths in product((2, 3), repeat=3):
            edges = fixed.copy()
            point = 12
            for (v, w), length in zip(pairing, lengths):
                for _ in range(length-1):
                    edges.append((v, point))
                    v, point = point, point + 1
                edges.append((v, w))
            rows = graph(edges)
            m, c = plan(rows, groups, stats=stats)
            valid(rows, m, c)
            total += 1
    need(total == 120 and stats["constraints"] == 2*total, "missing a constraint")
    print("two pentagons:", total, "forest edges:", stats["constraints"])


def bouquet(r, crossed=False):
    """The center is 0. Each mark sees exactly two noncentral vertices."""
    edges = rim([0, 1, 2, 3, 4])
    pairs = [{2*i+5, 2*i+6} for i in range(r)]
    for v, w in map(sorted, pairs):
        edges.extend(rim([0, v, w]))
    links = [(1, 2), (3, 4)] + [tuple(sorted(p)) for p in pairs]
    if crossed:
        for i in range(0, len(links)-1, 2):
            (a, b), (c, d) = links[i:i+2]
            links[i:i+2] = [(a, c), (b, d)]
        if r == 1:
            links = [(1, 5), (2, 6), (3, 4)]
    for i, (v, w) in enumerate(links, start=5+2*r):
        edges.extend([(i, v), (i, w)])
    return graph(edges), [{1, 2, 3}], pairs, {0}


def bouquets():
    stats = Counter()
    for r in range(1, 9):
        for crossed in (False, True):
            rows, groups, pairs, z = bouquet(r, crossed)
            m, c = plan(rows, groups, pairs=pairs, z=z, stats=stats)
            valid(rows, m, c)
    need(stats["flips"] > 0 and stats["pairs"] == 72, "missing pair cases")
    print("bouquets: 8 local, 8 crossed, component matches:", stats["pairs"],
          "flips:", stats["flips"])


def negatives():
    rows, groups, pairs, z = bouquet(1)
    two = graph([(1, 2), (2, 3)])
    edge = graph([(1, 2)])
    triple = graph([(1, 2, 3)])
    empty = frozenset()
    tests = [
        ("non-edge", lambda: plan(graph([(0,)]))),
        ("bad deletion sets", lambda: plan(rows, x={7})),
        ("bad deletion sets", lambda: plan(rows, y={0})),
        ("bad deletion sets", lambda: plan(rows, x={1}, y={1})),
        ("bad Z", lambda: plan(rows, z={7})),
        ("bad triple", lambda: plan(rows, [{1, 2}])),
        ("bad triple", lambda: plan(rows, groups * 2)),
        ("bad triple", lambda: plan(rows, groups, y={2})),
        ("bad pair", lambda: plan(rows, groups, pairs=[{1, 4}], z=z)),
        ("unprotected odd cycle", lambda: plan(rows, groups, pairs=pairs)),
        ("unprotected odd cycle", lambda: plan(rows, groups, z=z)),
        ("foreign edge", lambda: valid(two, graph([(1, 3)]), {2})),
        ("not a matching", lambda: valid(two, two, empty)),
        ("foreign payment", lambda: valid(two, edge, {4})),
        ("unpaid", lambda: valid(two, edge, empty)),
        ("over budget", lambda: valid(two, edge, {1, 2})),
        ("bad core or size", lambda: lift(triple, empty, edge, empty)),
        ("empty link", lambda: lift(triple, {4}, edge, empty)),
    ]
    for expected, test in tests:
        try:
            test()
        except Invalid as exc:
            need(str(exc) == expected, "wrong reason: " + str(exc))
        else:
            need(False, "accepted: " + expected)
    print("negative controls rejected for the expected reason:", len(tests))


if __name__ == "__main__":
    labelled()
    lifting()
    twin_cycles()
    bouquets()
    negatives()
