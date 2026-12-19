# Sources

The local finite checks use the Python standard library.

The [article](paper.pdf) credits the question of Erdős and Sauer, the covering conjecture of Aharoni and Zerbib, the private replacements of C. Davis and contributors, and the author's prior work.

- [Rigidity and two weak rows](https://github.com/Javilop/erdos-719-rigidity/tree/a08b8176c17f60a4978d1a7f1ff8f3de2bec83d9) gives the previous threshold and the two-face transfer rule.
- [Single private replacements for four-sets](https://github.com/Javilop/erdos-719-single-replacements/tree/b705824bd5c0db395b4b46728a6eb608235197f3) gives the selection lemma, including its formalization.
- [Ten triples after deletion and twenty-one four-sets](https://github.com/Javilop/erdos-719-twenty-one/tree/d1c9acaa57a057d07856ca05bff1587b2617641f) gives the finite threshold used after the structural reduction. Its own notices document the tools and data for those computations.

The [notice for the text and data](LICENSE-DATA) applies to the article and documentation. The [MIT license](LICENSE) applies to the code.

The new argument appears in the Dob modules. The Lean project and verification scripts adapt Javi Lopez’s MIT-licensed work in the following repositories.

- [Rigidity and two weak rows](https://github.com/Javilop/erdos-719-rigidity/tree/79066fbf320efe36e73d2e83f2bb80d3a7687950) for the Rig modules, earlier results and audit procedure.
- [Four incidences](https://github.com/Javilop/erdos-719-four-incidences/tree/ba9a70e014eb90aaa7f49e9e3a9a66c57e241608) for the build, workflow and formal checks.
- [Twenty-three](https://github.com/Javilop/erdos-719-twenty-three/tree/1cdd2979f1fab9fd198f8cba680d5607010e5f8e) for the common packing and decomposition framework.
- [Two private replacements](https://github.com/Javilop/erdos-719-two-replacements/tree/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa) for the Or modules and exchanges.
- [Single private replacements](https://github.com/Javilop/erdos-719-single-replacements/tree/b705824bd5c0db395b4b46728a6eb608235197f3) for the One modules.
- [Packing products](https://github.com/Javilop/erdos-719-packing-products/tree/fa2c0614df20f3042b5dc9b4ee314b355a25a08b) for Regions.

The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.
