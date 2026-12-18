# Paired roots in graph links in Lean 4

[Paper](paper.pdf) · [Graph statements](formal/RaizLiteral.lean) · [Link statements](formal/RaizClosure.lean) · [Public workflow](https://github.com/Javilop/erdos-719-paired-roots/actions/workflows/verify.yml)

## What is proved

In the two statements in [RaizLiteral](formal/RaizLiteral.lean), `B` is the vertex set, `H` denotes the original graph called *G* in the article and `D` is the set of vertices of degree at least three. `GraphBound` gives a matching and a set of vertices covering every edge outside that matching, with the stated allowance above the size of the matching. All theorem names below are in the namespace `Sauer.Roots`.

- `paper_one` gives both parts of Theorem 1. It counts the vertices of degree at least three **within** the induced graph on `D` that belong to odd cycles there. It also gives the quarter allowance under the independence condition.
- `paper_two` states Theorem 2 for groups of pairs and triples. The hypotheses allow intersections between the paid sets and the groups. `theorem_two_refined` gives the stronger bound of Section 9 with two matchings.
- `corollary_three` proves the covering and packing statement under `FewSchedule`, the successive deletions of link components from Corollary 3. `necessary` gives the obstruction for a minimal counterexample to the covering bound.
- `erdos_719_few_branches` gives the decomposition with the extra hypothesis `FewSchedule r (simplices H r)`. The comparison script checks five upstream definitions and the precise position of this hypothesis against the pinned version of Formal Conjectures. This proves a restricted case of Erdős #719.

The polynomial running time and illustrative examples are arguments in the paper. The Python examples are independent checks. No computations from them enter the proof.

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 on a system with Git, curl, Python 3 and the Lean toolchain. The workflow installs Lean on Ubuntu using the pinned helper in `ci`. The unmodified paper and the Python examples have their own job.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 87 local Lean files counting the audit module. The axiom check reads 282 reports for the new modules and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile six unchanged uses of the theorems, then change one premise or conclusion per example. A proof error is required in each changed example. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
