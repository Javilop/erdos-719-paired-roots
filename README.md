# Paired roots in graph links

Javi Lopez · 18 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](LEAN.md) · [Checks](checks/README.md) · [Erdős Problem 719](https://www.erdosproblems.com/719)

Take a finite simple graph *G*. Keep its vertices of degree at least three, with all edges between them, to form *H*. Measure degrees again, this time in *H*.

**If the union of all odd cycles in H contains at most two vertices of degree at least three in H**, one can find in polynomial time a matching *M* and at most |*M*| vertices meeting every edge of *G* outside *M*. This is the weak König–Egerváry property introduced by [Puleo](https://arxiv.org/abs/1308.2211).

More generally, if these *b* branch vertices on odd cycles are pairwise nonadjacent, Theorem 1 allows an excess of at most floor(*b*/4) over the matching size. For three such vertices the theorem also gives a witness when they span a single edge. In particular every *H* of maximum degree at most two passes the test. Section 18 gives examples where the ordinary vertex cover number exceeds the matching number by an arbitrarily large amount, even with a single branch vertex on odd cycles.

## What the proof uses

Independent marks of degree one or two encode a multigraph. Each nontrivial tree supplies two possible roots. The proof combines a cover from one choice with a matching from the opposite choice. The two orientations together can absorb one excess unit and still produce a valid witness.

Theorem 2 gives a quantitative bound using disjoint groups. Let *L* consist of vertices in *H* with a neighbor outside *H*. Take disjoint vertex sets *X* in *H* and *Y* in *L*, any vertex set *Z* in *H*, and disjoint groups of two or three vertices from *L* outside *X* and *Y*. Each odd cycle remaining in *H* after deleting *X* and *Y* must contain a whole triple, or a whole pair and a vertex of *Z*. Then

```text
min over matchings M of [(vertex cover number of G − M) − |M|]
    ≤ |X| + floor((|Y| + |Z|) / 2).
```

Here *G* − *M* deletes edges only. Section 9 refines this estimate using matchings on the vertices being paid. Sections 10–15 prove Theorem 1. For pairwise nonadjacent branch vertices, a cycle of inconsistent constraints supplies a leaf for one additional matching edge. Choosing where the constraint fails gives two bounds whose sum controls the excess.

The polynomial construction for Theorem 2 assumes valid groups as input. The small test suite checks the hypothesis directly by cycle enumeration.

## Scope for Erdős–Sauer

Corollary 3 gives a full face cover and packing for set families admitting successive deletions through components of graph links for which Theorem 1 gives zero allowance. Applied to the simplices in a uniform hypergraph, it gives the required decomposition on that class of inputs. This is a **partial result** on the Erdős–Sauer problem. The link argument builds on work by [Puleo](https://arxiv.org/abs/1308.2211), [Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md) and [Lopez](https://github.com/Javilop/erdos-719-light-faces/blob/ba46f3c15018534f3b8c7406700d13b82cc99d59/paper.pdf).

## Verification

The [article](paper.pdf) contains the general proofs. The [Lean 4 supplement](LEAN.md) proves both graph theorems, the refined inequality of Section 9, Corollary 3 and the decomposition under its link hypothesis. The article gives the complexity argument and illustrative examples. From the repository root with Python 3.10 or later, run

```sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/verify.py
```

The finite checks for Theorem 2 and the lift include exact comparisons on all 32,768 labelled graphs of order six, 5,240 lifted witnesses, two families of odd cycles with prescribed groups, and 18 negative controls.

[Testing notes](checks/README.md) · [Expected output](checks/counts.txt) · [File hashes](SHA256SUMS)

## Credit and licensing

The [source notes](THIRD-PARTY-NOTICES.md) and article bibliography record the antecedents. Javi Lopez directed the research with extensive assistance from OpenAI Codex in discovery, mathematics, programming, checks, drafting and revision.

[MIT license for code](LICENSE) · [CC BY 4.0 for text and data](LICENSE-DATA)
