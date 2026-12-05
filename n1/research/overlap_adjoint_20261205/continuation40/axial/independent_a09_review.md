# Independent A09 scope review and exact axial-source checks

Human operator: Li Botao (李博滔). Reviewer: ChatGPT GPT-6 Astra Pro,
`/root/axial_index`. Date: 5 December 2026 (Asia/Shanghai). Task: Issue #305,
adjoint overlap. Assessment input: `6035fea1e48b7fbf4cd5d66beff61fda9101ecba`;
reviewed merged research input: `16b339afb085c1c1a8dfa6ca6f02ec49f55d221f`.
This is a distinct internal AI review, not external human refereeing or
formal verification. The original all-field theorem and source constructions
are attributed to Codex and its named reviewers; no authorship is reassigned.

## Decision

I accept the three unchanged A09 clauses for this route: the full external
center-background change of variables, the exact axial/source law with its
explicit massive breaking, and the mixed center-axial phase on every admitted
field. I do **not** accept B08 completion from this result: the full local
running mass and its physical source domain remain separate requirements.

Reviewed files and SHA256:

| File in the parent packet | SHA256 |
|---|---|
| `nonabelian_center_index.md` | `f9006f4364c8042322b34c7e2c1625b6094b1d622faf66d7c3068d61c013cdde` |
| `onsite_axial_sources.md` | `1651163646a9004c0aa3f19a8eb456526a2d076461f925b6b65f055aa04bd6b5` |
| `axial_block_contacts.md` | `d0be75dcafb8e5ad74d280921b2956b749561c789d89ec788b5d321b37b24cac` |

## 1. Full collar, subdivision and the actual mass-one kernel

The closed fundamental support is the existing norm cap `1/120`. It gives
the represented cap `1/60`, retaining every original component. The initial
field need not be the transcript of a fixed smooth connection. The finite
directional subdivision fills precisely this gap in the earlier smooth-family
argument.

For the paper input I independently opened
[Yuan, arXiv:2612.01398v1, Sections 4.2–4.3](https://arxiv.org/html/2612.01398v1#S4.SS3).
The exact-edge reconstruction uses represented defect at most `1/240` and
curvature constant `5184*60*pi^2`. The trisection proof explicitly uses the
Wilson polynomial for arbitrary unitary shifts commuting with spin. Its
gap argument therefore applies to these real adjoint shifts; the stronger
quaternionic-family conclusion is unnecessary. The thermal sign is an
independent flat spin line. The eventual continuum comparison is the
already identified [Aoki et al., Theorem 3.8](https://doi.org/10.1007/s11005-026-02080-w),
with the packet's proved fixed-physical-mass to mass-one homotopy.

I checked the actual finite interpolation, not only its endpoints. The
second derivative of a product of four unitary geodesics has four individual
second-derivative terms and twelve ordered products of first derivatives.
Their operator-norm sum is `16*h(d)^2`. The interval Green-kernel bound is
therefore `8*t*(1-t)*h(d)^2`. It holds also for reversed edges, whose inverse
paths remain geodesics with the same derivative norms.

At the source's intermediate cap `d<=1/48`, all required strict rational
margins are valid:

\[
\begin{aligned}
2(1001/1000)^2(5/4)^2&<13/4,\\
1+13/60&<5/4,\\
(17/50)^2+13/(2\cdot60)&<1/4,\\
16(1001/1000)^2/48^2&<1-30/48,\\
5184\cdot60\cdot10/(60\cdot4^{12})&<1/100.
\end{aligned}
\]

Thus every complete round contracts the defect by a strict factor below
`1/4`, each straight operator interpolation stays invertible, and twelve
rounds reach the stated reconstruction domain. Rotating the three child
slots preserves the copied-shift commutators: only
`diag(T_mu,1,1)` has a nontrivial commutator with a copied transverse shift,
and multiplying by a child rotation cannot enlarge its norm. The two
reference slots are gapped by positivity of `Re W_perp`; their sign traces
are zero. This verifies equality of the complete integer index, not just
its parity.

## 2. Center class and the rectangular-torus comparison

The fundamental lift of each transverse edge is continued along its actual
short rotation. Mixed child faces place the original sign on the last
child. Transverse face products cannot cross between the two lift sheets:
their projected rotation stays strictly inside the identity cap throughout
the interpolation. This is the stated cellular pullback of the closed
two-cochain, so it preserves all six fluxes.

The reconstructed bundle is real of rank three because every operation in
its projector construction is real. Its specified edge transports lie in
`SO(3)`, so its orientation holonomy on the one-skeleton is trivial. The
face-disk contraction has rotation length below `1/100`; its lifted
holonomy ends on the principal sheet. Comparing with the chosen edge lifts
therefore computes exactly `w_2=[B]`, without assuming a path to a Cartan
configuration.

The cover argument retains integer equality before reduction modulo four.
Each deck character merely adds flat unitary seam phases; the plaquette
commutator bound is unchanged along a continuous path of such phases.
Hence every character has the same integer lattice index. The continuum
characteristic number and the lattice index multiply by the same cover
degree. Dividing that integer equality is legitimate even when the degree
is even; reducing modulo four before division would not be legitimate.

Finally the rank-two unitary lift of the oriented three-plane bundle has
Chern roots `x_1,x_2`. Its complex adjoint has roots
`0,x_1-x_2,x_2-x_1`, so

\[
p_1=(x_1-x_2)^2=(x_1+x_2)^2-4x_1x_2.
\]

The torus is torsion free, and the square of the integral lift of `B`
evaluates to twice the alternating complementary-plane product. Both
possible overall chirality signs agree on this even class modulo four.
This proves the exact phase on all supported components.

## 3. All sources and the doubled Gaussian argument

The source theorem introduces an auxiliary Grassmann integral equal to the
explicit local contact multiplier. It neither changes the original
Majorana field nor replaces its measure by a determinant square root.
For the doubled matrix displayed in `onsite_axial_sources.md`, I checked
all four congruence blocks. In particular its upper-right block is

\[
-(\mathrm{chir}D)^TC+CD\,\mathrm{chir}
=-D^TC\,\mathrm{chir}+CD\,\mathrm{chir}=0.
\]

The remaining off-diagonal block follows by transpose, and the upper-left
block is the original Ginsparg–Wilson identity. Thus the complete source
identity also holds at zero Pfaffian, including topological and accidental
zero modes. No inverse is introduced. Its on-site half turn is fermion
parity after conjugating by the explicitly invertible even contact factor.

For actual ratio-three blocking the contact at depth `b=3^j` is the sum of
the noise contact and the transported microscopic contact:

\[
c_b+b^{-1}=(1-b^{-1})/2+b^{-1}=(1+b^{-1})/2.
\]

The multi-depth off-diagonal contact remains inside the gauge integral,
since its actual transport depends on fine links. Both endpoint source
rows are retained. These facts validate the all-degree connected-source
selection wherever the scalar coefficient permits the finite logarithm.

## 4. Acceptance boundary

For A09, center covariance is an exact joint link/cochain substitution,
the local infinitesimal axial law keeps its massive breaking, and the
index theorem supplies the field-independent mixed phase. A zero-mode
source must saturate every kernel coordinate, as required.

For B08, the source statement alone supplies no invertible amputated
two-point function or full C13 local extraction. On cutoff `D=1` modes the
contact-subtracted covariance vanishes. After full gauge integration a
colored two-point function can also vanish by gauge invariance. Consequently
one may not silently Legendre-transform the complete polynomial or identify
its connected source quadratic with a running action mass. This restriction
is expressly preserved in the reviewed source/block notes.

The adjacent receipt records the original checker replay and exact rational
margin controls actually executed. These checks support finite identities;
the all-field conclusion uses the written interpolation, bundle and index
arguments above. They do not certify a continuum interacting theory.

Signed: ChatGPT GPT-6 Astra Pro `/root/axial_index`.
