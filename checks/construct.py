"""Construct a weak cover by orienting paired roots; graphs have integer labels."""
from collections import Counter
from itertools import combinations

from basics import adjacency, groups_ok, high_graph, induced, need, valid
from transfer import bipartite, residual


def choose_marks(a, high, stats):
    """Add a light vertex or exchange one mark for a gain in served vertices."""
    marks = set()
    light = a.keys() - high
    while True:
        for i in sorted(light - marks):
            if not (a[i] & marks):
                marks.add(i)
        for v in sorted(light - marks):
            if not any(not a[y] & marks for y in a[v] & high):
                continue
            u, = a[v] & marks
            if any(a[z] & marks == {u} for z in a[u] & high):
                continue
            marks.remove(u)
            marks.add(v)
            stats["swaps"] += 1
            break
        else:
            return marks


def mark_tree(a, marks, root, skip=None):
    """Span one component from the root, matching each child to its mark."""
    visited = {root}
    assigned = {}
    todo = [root]
    while todo:
        v = todo.pop()
        for i in sorted(a[v] & marks):
            if i == skip:
                continue
            for w in a[i] - visited:
                visited.add(w)
                assigned[w] = i
                todo.append(w)
    return visited, assigned


def split(a, marks):
    """Keep both choices on trees. Saturate all vertices of cyclic components."""
    fixed, common, choices, tokens = {}, set(), [], {}
    left = a.keys() - marks
    while left:
        root = min(left)
        part, tree = mark_tree(a, marks, root)
        left -= part
        labels = set().union(*(a[v] & marks for v in part))
        spare = labels - set(tree.values())
        if spare:
            i = min(spare)
            anchor = min(a[i])
            seen, assigned = mark_tree(a, marks, anchor, skip=i)
            need(seen == part, "lost a vertex")
            assigned[anchor] = i
            fixed.update(assigned)
        elif len(part) == 1:
            common.add(root)
        else:
            leaves = sorted(v for v in part if len(a[v] & marks) == 1)
            need(len(leaves) >= 2, "too few leaves")
            pair = []
            for side, v in enumerate(leaves[:2]):
                tokens[v] = len(choices), side
                _, assigned = mark_tree(a, marks, v)
                pair.append((v, assigned))
            choices.append(pair)
    return fixed, common, choices, tokens


def literals(a, high, flexible, marks, tokens, stats):
    """A missing entry means exclusion on both sides."""
    result = {}
    for y in sorted(flexible):
        if a[y] & marks:
            if y in tokens:
                result[y] = tokens[y]
            continue
        v = min(a[y] - high)
        u, = a[v] & marks
        need(len(a[u] & high) == 1, "improving exchange available")
        z, = a[u] & high
        need(a[z] & marks == {u}, "non-unique service")
        t, b = tokens[z]
        need(tokens[v] == (t, b ^ 1), "wrong companion")
        result[y] = tokens[z]
        stats["unserved"] += 1
    count = Counter(t for t, _ in result.values())
    need(all(k <= 2 for k in count.values()), "overused variable")
    return result


def protect_pairs(component, bits, lit, pairs, stats):
    """Match active pairs to forest components, then flip components for side 1."""
    choices = {}
    links = set()
    for pair in pairs:
        if not pair <= lit.keys():
            continue
        name = -1 - len(choices)
        choices[name] = {}
        for v in sorted(pair):
            t, b = lit[v]
            choices[name][component[t]] = bits[t] ^ b
            links.add(frozenset((name, component[t])))
    matching, _ = bipartite(adjacency(links))
    need(len(matching) == len(choices), "pair without a component")
    flip = {}
    for edge in matching:
        name, c = sorted(edge)
        flip[c] = choices[name][c]
    for t in bits:
        bits[t] ^= flip.get(component[t], 0)
    stats["pairs"] += len(choices)
    stats["flips"] += sum(flip.values())
    for pair in pairs:
        if pair <= lit.keys():
            need(any((bits[lit[v][0]] ^ lit[v][1]) == 0 for v in pair),
                 "unprotected pair")


def color(size, groups, lit, pairs, stats):
    """One parity edge per active triple, always joining distinct components."""
    neighbors = [[] for _ in range(size)]
    component = list(range(size))
    for group in groups:
        if not group <= lit.keys():
            continue
        candidate_edges = combinations((lit[v] for v in sorted(group)), 2)
        for (u, a), (v, b) in candidate_edges:
            if component[u] == component[v]:
                continue
            parity = 1 ^ a ^ b
            neighbors[u].append((v, parity))
            neighbors[v].append((u, parity))
            component = [component[u] if c == component[v] else c
                         for c in component]
            stats["constraints"] += 1
            break
        else:
            need(False, "no forest extension")
    bits = {}
    for i in range(size):
        if i in bits:
            continue
        bits[i] = 0
        stack = [i]
        while stack:
            v = stack.pop()
            for u, parity in neighbors[v]:
                if u not in bits:
                    bits[u] = bits[v] ^ parity
                    stack.append(u)
                need(bits[u] ^ bits[v] == parity, "parity failure")
    protect_pairs(component, bits, lit, pairs, stats)
    for group in groups:
        if group <= lit.keys():
            need(len({bits[lit[v][0]] ^ lit[v][1] for v in group}) == 2,
                 "monochromatic group")
    return bits


def plan(rows, groups=(), x=frozenset(), y=frozenset(), *,
         pairs=(), z=frozenset(), stats=None):
    """Return a matching and cover satisfying the theorem. Check the hypothesis."""
    if stats is None:
        stats = Counter()
    a = adjacency(rows)
    high, flexible, h = high_graph(rows)
    need(x <= high and y <= flexible and not (x & y), "bad deletion sets")
    groups = tuple(frozenset(g) for g in groups)
    used = x | y
    for g in groups:
        need(len(g) == 3 and g <= flexible and not (g & used), "bad triple")
        used = used | g
    need(z <= high, "bad Z")
    pairs = tuple(frozenset(p) for p in pairs)
    for p in pairs:
        need(len(p) == 2 and p <= flexible and not (p & used), "bad pair")
        used = used | p
    need(groups_ok(h, groups, x | y, z, pairs), "unprotected odd cycle")
    marks = choose_marks(a, high, stats)
    fixed, common, options, tokens = split(a, marks)
    lit = literals(a, high, flexible, marks, tokens, stats)
    bits = color(len(options), groups, lit, pairs, stats)
    choices = []
    for side in (0, 1):
        roots, assigned = set(common), dict(fixed)
        for j, pair in enumerate(options):
            i = bits[j] ^ side
            roots.add(pair[i][0])
            assigned.update(pair[1-i][1])
        payment = a.keys() - marks - roots
        matching = {frozenset((v, w)) for v, w in assigned.items()}
        need(len(payment) == len(matching), "unbalanced roots")
        omitted = {v for v in y if v in lit and bits[lit[v][0]] ^ lit[v][1] == side}
        sub = induced(rows, roots)
        extra, cover = residual(sub, x | omitted | (z if side == 0 else set()))
        choices.append((matching, payment | cover, extra))
    allowance = len(x) + (len(y) + len(z)) // 2
    witnesses = []
    for side in (0, 1):
        m, c, _ = choices[side]
        m = m | choices[1-side][2]
        valid(rows, m, c, len(c))
        witnesses.append((len(c) - len(m), m, c))
    need(sum(w[0] for w in witnesses) <= 2*len(x) + len(y) + len(z), "sum bound")
    _, m, c = min(witnesses, key=lambda w: w[0])
    valid(rows, m, c, allowance)
    return m, c
