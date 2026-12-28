# Physical lattice to holomorphic twist: quantum Q-action and semi-chiral ring

**Research goal.** Starting from the actual selected four-dimensional pure N=1 SU(2) adjoint-overlap continuum construction, derive the perturbative quantum supercharge action on the matching physical semi-chiral local operator complex, and compare it to the corresponding pure gauge specialization of Li–Liu–Chang, [Holomorphic Feynman diagrams in four dimensions and the quantum BPS ring, v2](https://arxiv.org/abs/2611.24160v2). The paper TeX source is pinned at [All-loop-holomorphic-kernels commit f927e349](https://github.com/lbotao399-stack/All-loop-holomorphic-kernels/commit/f927e3492c1c8b730026041478fcc8ab62741a4a), `main.tex` blob `03cf6561b8a6c42e03b77ed6a5c686c1da0d7363` (exact blob verified). Establish the full quantum semi-chiral ring comparison, including products and relations; identify any genuinely nonperturbative contributions separately. This is a distinct research workflow, coordinated with but not merged into the Xu-gap or flagship score systems.

## Objects and matching

1. Fix the same physical continuum theory, vacuum/source normalization, coupling and generators. The lattice regulator need not have an exact supersymmetry at positive spacing; take its constructed continuum limit and establish the local renormalized action before comparing it. Restrict the twisted target to the identical pure N=1 gauge theory, not N=4 matter-sector operators.
2. Construct the relative physical local complex of the chosen supercharge, including derivative jets and gauge/EOM/BRST or BV resolution as appropriate. Use the same engineering/spin/R charges and fermion parity to register the explicit field and operator dictionary. Fix the renormalized composite/contact/improvement scheme and the physical parameter matching to the twist loop parameter.
3. Let the loop-filtered operators be D_phys = sum h^n D_phys,n and D_tw = sum h^n D_tw,n in the matched *formal perturbative* complexes. Construct F = sum h^n F_n with D_tw F = F D_phys. At order n, the unknown F_n must solve
   D_tw,0 F_n - F_n D_phys,0 = sum_(i+j=n, i>0) F_j D_phys,i - sum_(i+j=n, i>0) D_tw,i F_j.
   Freeze the classical map, gauge/EOM quotient, common source normalization and representatives before reading nonzero obstruction classes. Classical equivalence alone is not a quantum chain map. For a D_phys,0-closed representative x, the physical d2 obstruction is the class of D_phys,2 x + D_phys,1 x1, where D_phys,0 x1 = −D_phys,1 x; compare on the same E2 page. Analogously higher pages retain every lower correction.
4. Compare the renormalized physical multiplication m_phys with the actual marked quantum product m_tw on corresponding complexes. Display a chain-level product homotopy when they differ by exact terms, verify induced cohomological multiplication and all relations of the full matching semi-chiral ring; where required prove compatible higher coherences and derivative operations. A vector-space isomorphism is not a ring proof.
5. Treat nonperturbative terms separately: an equality of every formal coefficient does not prove equality of exact physical operators at finite coupling. The earlier native physical Q-action and source normalization research supplies useful inputs here.

## Work packets and acceptance order

| Packet | Required deliverable |
|---|---|
| T0 | Exact source pins, pure N=1 twist operator catalogue, physical dictionary, loop/charge conventions, classical quasi-isomorphism or precisely defined comparison domain. |
| T1 | Physical continuum Ward insertion yields Q1 with the original source and contact scheme. Test the previously studied Tr(F++ F++)/supercurrent curl and additional independent matching generators, including explicit signs and coefficients. |
| T2 | Genuine nontrivial Q2 operator action from the physical scheme; lower-order corrections and all necessary operator mixing/contact terms retained. An exact vanishing is a result only when the physical comparison is proved. |
| Tn | General all-order chain-map/obstruction proof or explicit order-by-order certificates; catalog both passing and open targets, never infer all Qn from one example. |
| R | Physical versus marked quantum product, Q-closed representatives and quantum relations, full semi-chiral cohomology ring in the stated theory and domain. |
| NP | Distinguish same formal asymptotic coefficients from exact physical nonperturbative corrections, including source normalization and common continuum/volume limits. |

All claims must be tied to immutable primary source and physical-lattice definitions, exact proof or reproducible independent certificates, and an explicit review of the relevant representative scheme. The paper's quantum comparison hypothesis in Appendix B is a question to establish in this workflow, not an assumption for an unconditional result. The physical source suppliers already in the parent repository remain available; no grading rule is modified by this workflow.
