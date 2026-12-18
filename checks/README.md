# Checks for paired roots

Run `python3 -B checks/verify.py` from the repository root with Python 3.10 or later. This requires only the standard library. The driver repeats the tests under two hash seeds and compares both outputs with [counts.txt](counts.txt).

## Construction

`construct.plan` accepts a simple graph as a set of two-element frozensets of integers. It returns a matching and a set of vertices hitting every edge outside that matching. The optional arguments `groups`, `pairs`, `x`, `y`, and `z` specify the triples, pairs and deletion sets of the theorem. The code checks the odd-cycle condition by direct enumeration for these small tests. Searching for an optimal choice of the sets is unnecessary.

For example, from the `checks` directory, try a pentagon and five leaves.

```python
from basics import graph, valid
from construct import plan

rows = graph([(i, (i+1) % 5) for i in range(5)] +
             [(i, i+5) for i in range(5)])
matching, cover = plan(rows, groups=[{0, 1, 2}])
valid(rows, matching, cover)
```

[construct.py](construct.py) chooses light marks, builds the two sets of roots, selects the parity constraints and assigns components to pairs. [transfer.py](transfer.py) handles residual matchings and covers, including the bipartite matching used for the pairs. It also checks the lift back to the original set system.

## Independent comparisons

[basics.py](basics.py) checks matching, coverage and cost directly. Its exact reference procedure enumerates all vertex sets that could be paid. The unpaid edges must form a matching. Once they are fixed, a matching recurrence on the remaining vertices gives the largest possible extension. This computes the minimum difference between cover size and matching size without choosing any roots.

[controls.py](controls.py) runs four positive suites and negative controls.

- Every labelled simple graph on six vertices is tested. In the graph induced by vertices of degree at least three, delete the vertices with at least three neighbors there. Use `y` for the flexible deletions and `x` for the rest. Pick a triple from each remaining odd cycle. The exact minimum must be at most the difference returned by the construction, which must be at most the theorem's allowance. The log counts the allowance as sharp when it equals the exact minimum.
- For every family of three-sets or four-sets on five points and every core of the appropriate size, use each nonempty graph link whose high graph has maximum degree at most two. The lift checks coverage, the budget and compatibility with all surviving members.
- Two pentagons each have three designated vertices. The tests pair these six positions in all 15 ways and independently join each pair by a path of length two or three. Each pentagon's other two vertices share a new light neighbor.
- A pentagon and one to eight triangles share a center. Each triangle provides a pair and the pentagon a triple. The tests use both local and crossed connections through degree-two vertices.
- Eighteen invalid inputs or witnesses must fail with the specified reason. An unexpected exception or a different reason fails the run.

The tests check finite instances. The general bounds follow from the mathematical arguments in the paper.
