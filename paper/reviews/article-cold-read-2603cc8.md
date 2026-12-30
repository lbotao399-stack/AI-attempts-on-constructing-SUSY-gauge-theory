# Independent blind article reading, author head 2603cc8

Reader: a new OpenAI-family agent with no inherited context. It received only the exact article, generated table and the twenty fixed questions without answers. The answer key was withheld during reading.

- Article source SHA256: `7b10805585a301ce5ca4beb1d7b54c1ebee8164a40a5d471dbf265144ac8a531`.
- Included table SHA256: `7b7f3ec5eed20d04c78ac53b3a71c232049af66ecabcdda3259eb8a0da588518`.
- Assessment: 18/20 under the unchanged fixed key (90%). Q7 and Q17 are counted as mismatches: the reader properly distinguishes unproved collar-removal universality and a possible norm-limit obstruction from the stronger claims in the original key. Only the time-dependent Q19 answer was updated to reflect the author's seven formal steps; no question or threshold changed.

## Reader's answers

1. SU(2) gauge theory with one adjoint Majorana gluino.
2. Neither uniqueness of the continuum limit nor a mass gap is claimed. Almost-every-sector vacuum uniqueness is a distinct target assertion.
3. Selected subsequences a_n→0, L_n→∞, g_n→0, with parity-preserving renormalization matrices; cutoff limit first at fixed physical period, infinite-volume limit afterward.
4. A probability average of vacuum-sector correlations. Almost every sector is claimed to satisfy positive-energy Minkowski reconstruction, vacuum uniqueness, locality, covariance and supersymmetry. The interaction criterion remains open.
5. Left-handed and right-handed chiral gluino bilinears and curvature–gluino products Tr F_{ρσ} λ_α.
6. Gaussian composite operators already have nonzero connected correlations. Instead, the article requires absence of a nonzero homogeneous distributional short-distance scaling limit, motivated by logarithmic corrections. This remains unproved.
7. The cutoff restricts every plaquette to a collar near the identity. It changes perturbation theory through a finite coupling shift and higher-dimensional terms.
8. Adjoint Neuberger overlap operator with Hermitian Wilson kernel mass −1. Gluinos are antiperiodic in all four directions.
9. The Pfaffian of CD_m, up to fixed Berezin normalization.
10. Strictly positive for 0<m≤1, nonnegative at zero mass, with a positive massless partition function.
11. The SU(2) center acts trivially on the adjoint, and the gluino mass bilinear is gauge invariant. The SU(5) construction instead excludes masses through its center.
12. Residual Z4 chiral symmetry; the adjoint index is divisible by four on the admitted support, making the anomalous phase trivial at α=π/2.
13. The intended decrease is 6 log(3)/(8π²), with gauge contribution 22/3 and gluino contribution −4/3. The stronger summable running-coordinate remainder is not proved by the supplied leading asymptotic.
14. The norm contracts by a fixed factor after relevant and marginal terms are removed. Irrelevant terms scale by b^(4−w), supplemented by quantitative cluster and nonlinear estimates.
15. Exact finite-cutoff reflection positivity is not asserted. A vanishing-error comparison to positive-semidefinite matrices supplies continuum reflection positivity.
16. The lattice explicitly breaks supersymmetry. Continuum recovery is claimed through exact Ward identities, subtraction of permitted mixing, vanishing breaking insertions, renormalized conserved currents and consistent contact terms.
17. Matrix-element convergence on the common domain, not strong convergence. Growing-radius surface contributions can obstruct a norm limit.
18. The stress tensor fixes the supercurrent normalization.
19. Steps 01, 02, 03, 04, 06, 11 and 24 have Lean proofs.
20. Written proof means an argument in the project notes, written and reviewed by AI systems. No human expert has checked those arguments. They are not yet assembled into a complete formal target proof.

Reader's ambiguity observations: the theorem is explicitly marked claimed whereas some individual statements use declarative language; Step05 is asymptotic rather than exact finite reflection positivity; Step12 distinguishes intended stronger running estimate from supplied leading asymptotic; Step26 calls y the anomaly while the theorem permits y=0. These distinctions are identifiable from the article and table.
