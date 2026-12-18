# Sources

This release contains original text and code. Its Python checks use only the standard library.

- The problem is due to Erdős and Sauer. See [Erdős, Section IV.3](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8) and the [entry edited by Thomas F. Bloom](https://www.erdosproblems.com/719).
- [Puleo](https://arxiv.org/abs/1308.2211) introduced the weak König–Egerváry property used here. The article discusses graph results of [Kandasamy](https://arxiv.org/abs/2610.15269) and [Tsujimura](https://arxiv.org/abs/2611.11128).
- [C. Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md) give the underlying link reduction.
- [J. Lopez, One light face per member](https://github.com/Javilop/erdos-719-light-faces/blob/ba46f3c15018534f3b8c7406700d13b82cc99d59/paper.pdf) gives a related sufficient condition.

See the [paper](paper.pdf) for precise statements and references. The [license for text and data](LICENSE-DATA) and [code license](LICENSE) apply to the respective original materials.

The general definitions, decomposition lemmas and build scripts reuse the author’s [previous Lean project](https://github.com/Javilop/erdos-719-twenty-three/tree/1cdd2979f1fab9fd198f8cba680d5607010e5f8e) under MIT. The Link modules and Divisions reuse the [link project](https://github.com/Javilop/erdos-719-link-switches/tree/b34effea26c7ea733796237379eba0e2949d543e) under MIT. LightPair is from the [light-face project](https://github.com/Javilop/erdos-719-light-faces/tree/570243199fdf8d595cb20432485656f1569c33e7). The Raiz modules contain the new proofs. The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.
