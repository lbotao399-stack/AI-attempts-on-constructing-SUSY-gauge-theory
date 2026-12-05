# Distinct internal review of E01 on the thermal rectangular torus

Issue #305. Human operator Li Botao. Reviewer OpenAI Codex, `/root/score`. Input main `6035fea1e48b7fbf4cd5d66beff61fda9101ecba`. The [operator classification](e01_symmetry_audit.md) has SHA-256 `b93276188d784e7068d47520a4b9ed5302e9b79a34fbb0a72ad105c3fb08bc75`; the [exact checker](e01_rectangular_check.py) has SHA-256 `3d59669c4ad8cc26a2965c47f65f651e9e20fa42c06b03ada084fa7e1b4d6942`.

**Decision.** Accept the local polynomial classification through dimension $9/2$ for overlap E01 at zero background, with the stated covariant pullback of backgrounds. The [full gate](../../milestones/ledger.json) asks for the actual coordinate and discrete symmetries, all spinor mixing channels, divergences, variational and algebraic relations, relevant terms and possible anomaly classes. The target-jet quotient assumes the stated interacting canonical equations. Its representatives are potential breakings. Existence of a local interacting insertion expansion and a conserved renormalized supercurrent remain open.

**Symmetry and sources.** I checked the four reflection matrices on the donor spin basis: each preserves $C$, has determinant one and negates precisely the corresponding Clifford vector. Deck continuation implements time reversal with the original antiperiodic spin sign. Equal spatial periods alone permit axis permutations; time-space interchange changes that sign. Gauge invariance forces a quadratic color trace or the alternating cubic; all single-adjoint traces vanish, including covariant derivatives. The one-form background and the fermion parity of an odd source agree with the actual measure. At fixed links the physical source polynomial and its onsite axial representative differ by an invertible contact. If two source rows are $h,k$, substituting two independent odd coefficients into that multiplier gives the cross coefficient $-hC^{-1}k^T$. This applies coefficientwise to gauge-dependent rows and difference stencils. In a single cubic insertion the same-site color contraction vanishes against the alternating tensor. A nonzero mass supplies the dimension-one spurion $m/a$; the doubled Gaussian Schur complement is $CD_m/(1-m)$ and its source is $\eta/(1-m)$ before rescaling. [Physical sources](ward20_current_and_defect.md) · [Axial selection](onsite_axial_sources.md) · [All-component center index](nonabelian_center_index.md).

**Independent counts.** Reflections distinguish all sixteen Clifford blades. Each plane and derivative-plane orbit contributes one tensor per allowed derivative position. The even plane blades commute with chirality, so they need the mass spurion. Derivative blades have odd Clifford degree. For each of the ten symmetric bilinear blades I independently checked the quarter-turn action on the cubic tensor: the bilinear sign is $+1$ for vectors and $-1$ for two-forms, and the resulting output transforms by $-i\,\mathrm{chir}$. As an independent Fierz count, for every signed coordinate transformation represented by a spin lift $S$ I averaged

$$
\frac{\operatorname{Tr}(S)}6
\left[(\operatorname{Tr}S^{-1})^3
+3\operatorname{Tr}(S^{-1})\operatorname{Tr}(S^{-2})
+2\operatorname{Tr}(S^{-3})\right].
$$

This is the character of linear maps from the symmetric third spinor power to the output spinor. It is unchanged by the choice of either lift. Using exact spin matrices gave $5,3,1$ for group orders $16,32,96$. For the last group I independently obtained the [Wilson thermal Fierz identities (6)](../stage30_20261124/wilson/ward/thermal_channels.md): the temporal vector equals the negative spatial vector sum, the electric two-form sum and the negative magnetic two-form sum, and is nonzero. The [native comparison](../../supercurrent_channels.md) uses a larger proper-hypercubic group; its vanishing cubic multiplicity has different hypotheses.

**Quotient.** The color trace product rule identifies one divergence per derivative-plane orbit. The Clifford sign of the gluino equation is negative when the derivative direction belongs to its plane, positive otherwise. In the gauge equation $\operatorname{tr}(T_iT_j)=-\delta_{ij}/2$ multiplies the component coefficient $-g^2/2$, producing $g^2/4$. I independently built the relations on 24 unsummed derivative slots and 80 symmetrized cubic tensor entries. After removing divergences, successive cumulative ranks for the Bianchi, gluino and gauge equations were

| Equal spatial periods | Planes | Derivatives per position | Cubics | Bianchi | With gluino | With gauge | Remaining |
|---|---:|---:|---:|---:|---:|---:|---:|
| All distinct | 6 | 24 | 5 | 4 | 10 | 13 | 16 |
| Exactly two equal | 4 | 14 | 3 | 3 | 7 | 9 | 8 |
| All three equal | 2 | 6 | 1 | 2 | 4 | 5 | 2 |

The unsummed Bianchi, divergence and variational equations generate the full tensor relation space at this dimension; finite-group averaging passes these relations to the invariant subspace. The singular, thermal and coincident contact terms of the finite-cutoff Ward identity retain their original meanings. I also ran `/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/overlap_adjoint_20261205/e01_rectangular_check.py` on the reviewed bytes. All three rows passed.

Signed by OpenAI Codex, distinct internal scope reviewer `/root/score`.
