# The limiting eigenvalue law of sparse random digraphs

Lean 4 proofs, with a [note](note/limiting-law.pdf) that states the results and outlines the proof.

## The result

We prove smoothness up to the unit circle for the limiting eigenvalue law of directed Erdős–Rényi graphs with n vertices and fixed mean degree d > 1, everywhere except at the origin, where it has a point mass. For undirected graphs, by contrast, the corresponding law has point masses on a dense set of real numbers. The directed law, whose existence was known, describes the eigenvalues of A/√d as n → ∞, where A is the adjacency matrix.

Prior work showed that nearly all eigenvalues outside the giant strong component are zero, which suggests that the nonzero eigenvalues are as numerous as the vertices of the giant component. We prove that a positive fraction of the eigenvalues of the giant component is zero for every d > 1, and at least half in the limit d → 1, settling this conjectured formula of Neri and Metz in the negative. The correct number is, to leading order, the largest number of vertices that disjoint directed cycles can cover.

**Model.** Each of the n² possible edges, loops included, is present independently with probability d/n.

**Density.** On 0 < |z| < 1 the law has a positive density, whose limit at the unit circle, from inside the disk, is (1 − 1/d)/π. There is no mass on the circle or outside it.

**Giant strong component.** The limiting fraction of zero eigenvalues is at least 1 − s² + (d²/2) e^(−3d) s³, where s is the positive solution of s = 1 − e^(−ds). The number s² is the limiting fraction of vertices in the giant strong component, by a theorem of Karp that is also proved here. So the limiting fraction of nonzero eigenvalues is strictly smaller than this fraction of vertices. One reason is that two vertices whose only outgoing edge leads to the same vertex cannot both lie on disjoint cycles.

**Mean degree close to one.** As d → 1 the limiting fraction of nonzero eigenvalues is about 2(d−1)², half of the fraction of vertices in the giant strong component. Nearly all of these eigenvalues lie at distance of order d − 1 from the unit circle. At this scale their radial distribution converges with all derivatives to a function given by an equation in law.

**Equation.** For 0 < q < 1 the mass of the disk |z|² ≤ q is the mean of q/(q + UV), where X is the unique nonnegative solution in law, not identically zero, of X = V/(q + UV). Here U and V are independent sums of a Poisson number, with mean d, of independent copies of X, divided by d.

## What to read

| File | Content |
|---|---|
| [SparseLawChallenge/LimitingLaw.lean](SparseLawChallenge/LimitingLaw.lean) | **The statements**, with every definition. Imports only Mathlib |
| [note/limiting-law.pdf](note/limiting-law.pdf) | The statements in ordinary notation, earlier work, outline of the proof |
| [SparseLawSolution/LimitingLaw.lean](SparseLawSolution/LimitingLaw.lean) | Their proofs from the library |
| [SparseLaw](SparseLaw.lean) | The library |

| Statement | Lean name, in `SparseLaw.LimitingLaw` |
|---|---|
| Existence and uniqueness of the law. Known: Sah, Sahasrabudhe, Sawhney, [arXiv:2310.17635v2, Theorem 1.1](https://arxiv.org/abs/2310.17635v2), and in Lean Coste, Zhu, [PALOMAR-2026-12-18-000135](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000135) | `limit_law_exists` |
| Density, and three terms of the mass near the circle | `density`, `edge_expansion` |
| Zero eigenvalues and disjoint cycles | `nonzero_mass` |
| Size of the giant strong component. Known: Karp, [doi:10.1002/rsa.3240010106](https://doi.org/10.1002/rsa.3240010106), and Bloznelis, Götze, Jaworski, [arXiv:0911.3013v1, Theorem 1](https://arxiv.org/abs/0911.3013v1) | `giant_component` |
| Lower bound for the fraction of zero eigenvalues | `zero_mass_lower` |
| Limit of mean degree one | `critical_law_exists`, `critical_profile`, `nonzero_mass_critical` |
| Equation for the mass of disks | `radial_equation` |

No theorem from the literature is assumed. For 1 ≤ n < d the edge probability d/n is replaced by one. There is no rate of convergence, no closed formula for the fraction of zero eigenvalues, and no statement about the density near the origin. The facts about undirected graphs and about the eigenvalues outside the giant strong component are cited, not proved here.

## Earlier work

**The law itself is known.** Sah, Sahasrabudhe and Sawhney ([arXiv:2310.17635v2, Theorem 1.1](https://arxiv.org/abs/2310.17635v2)) proved that it exists. Coste and Zhu ([arXiv:2609.18369v1, Proposition 5 and Lemma 6](https://arxiv.org/abs/2609.18369v1), [PALOMAR-2026-12-18-000135](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000135)) described it by a recursion on the Poisson tree, which goes back to the cavity equations of Rogers and Pérez Castillo and of Metz, Neri and Rogers. Their [Lean library](https://github.com/yizhezhu093/spectral-edge-directed-er-lean) proves existence, uniqueness, rotation invariance, full support and the lower bound e^(−d) for the point mass at the origin (equation (1.6) of the paper), which `zero_mass_lower` improves. The proofs here import it and use its limit theorem and its formula for the mass of disks.

**Undirected graphs.** Salez ([arXiv:1302.4423v2, Theorem 1](https://arxiv.org/abs/1302.4423v2)) proved that the point masses of the limiting law are exactly at the totally real algebraic integers, a dense set of real numbers.

**Zero eigenvalues.** Pittel and Poole ([arXiv:1405.4022v2, Theorem 1.2 and Section 10](https://arxiv.org/abs/1405.4022v2)) showed that all but a polylogarithmic number of the vertices outside the giant strong component lie on no directed cycle, so nearly all eigenvalues outside this component are zero. Neri and Metz ([arXiv:1908.07092v11, equations (45) and (46)](https://arxiv.org/abs/1908.07092v11)) derived by the cavity method, for random digraphs with a prescribed degree distribution, that the fraction of nonzero eigenvalues equals the fraction of vertices in the giant strong component. They describe the results of their paper as conjectures. In the present model their formula gives s², so it does not hold in this model for any d > 1. Other degree distributions and weighted edges are not treated here.

The size of the giant strong component is due to Karp ([doi:10.1002/rsa.3240010106](https://doi.org/10.1002/rsa.3240010106)). Both parts of `giant_component` are Theorem 1 of Bloznelis, Götze and Jaworski ([arXiv:0911.3013v1](https://arxiv.org/abs/0911.3013v1)) for one type of vertices. Łuczak ([doi:10.1002/jgt.3190140210](https://doi.org/10.1002/jgt.3190140210)) proved independently that there is a unique giant strong component for a prescribed number of edges. A search on 31 December 2026 found no earlier Lean proof of Karp's theorem. Its analogue for undirected graphs has Lean proofs ([PALOMAR-2026-12-25-000125](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000125), [TauCeti](https://github.com/TauCetiProject/TauCeti/pull/73355)).

A literature search on 30 December 2026 found no earlier proof of a density for this law, of its regularity, of the equality between the limiting fractions of nonzero eigenvalues and of vertices covered by cycles, of the strict inequality with the giant strong component, or of a limit as d → 1. The [note](note/limiting-law.pdf) has more references.

## Checking the proofs

The toolchain is Lean 4.36.0 with Mathlib 4.36.0. Lake also fetches the library of Coste and Zhu at a fixed revision, from a [copy](https://github.com/jeremygatineau/spectral-edge-directed-er-lean/tree/root-package) of their repository. The copy has their Lean package at the root, unchanged, because the Palomar verifier does not support packages in a subfolder.

```sh
lake exe cache get
lake build
make comparator
```

`make comparator` needs `bubblewrap`. It checks that the proved statements are those of the statement file, that they use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and that independent kernels accept the proofs. `make audit` checks the axioms of the whole library, and `make lean-replay` replays it in several kernels.

## How this was made

The mathematics, the Lean proofs and the documentation were produced by AI systems, mainly Claude Opus 5.6 and GPT-6.3 Astra, under the author's direction. The author checked the statements. No human expert has refereed the work. [formalization.yaml](palomar/limiting-law/formalization.yaml) has the details.

## License

[Apache 2.0](LICENSE).
