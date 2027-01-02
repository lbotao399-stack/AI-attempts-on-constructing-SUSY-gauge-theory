# Exact rank-four mixed derivative of the actual native low one-fermion row

Scope: a concrete contact component of the true native local low arm at the flat branch, not the complete physical Ward coefficient or a new native replay. Native source pin 986dd35e0c0c930b90b0cd5886fb066ff7126be0. Uses ACTUAL_SELECTED_GAUSSIAN_CONTACT for the actual reference measure and its reweighting; the exact scalar/residual/contact terms there remain necessary.

## 1. Actual fine-only and coarse-only factors

In YM/CF/Peaks/Coeur.lean and Harbor.lean, using the selected stage, ratio, cutoff and true chirality u:
```
A_u = foal j u M G x,                 B_u = wh j L ho u M G x,
T_u = ticketT (Thread j) u M G x,
C_u = T_u A_u,
H = halves = sum_(v in Bool) B_v C_v,
X = H^-1,
K_u = pine_u hood = A_u X B_u hood.
```
The last hood is the exact native retained-address selector, YM/CF/Peaks/Shape.lean hood = endorse G 1, and is independent of either gauge profile. Here H is a native fermionic inverse block, not the gauge E Gram or Gaussian covariance.

These are exact source-specific dependencies: A_u=foot(skewE ... x.1) only fine; B_u= lobe(u)(1-hood)+endorse(skewE ... x.2) only coarse. Thread j is Peaks.cloth (YM/CF/Vault/Horse.lean). The native cloth is S mosaic S+(1-S)mosaic(1-S), with fixed lobe S (Peaks/Call). Mosaic=douse average, whose drag path in Peaks/Bunch.lean depends only on x.1 fine, not x.2. The native ticketT is cloth^-1 lobe(u)+star(cloth(icec x))(1-lobe(u)); both terms are fine-only since icec=(ice x.1,ice x.2). For actual group profiles icec unionP=unionP (Peaks/Fly.revI), so on the honest real group turns the second term is the adjoint of that same cloth. No derivative of a fictitious unconstrained complex profile has been substituted.

At the guarded flat source the original skew_flat and other flat formulas give each of A,B,T,H,X,hood as a spatial/spin matrix tensor color identity. The actual chosen low arm is analytic around the flat profile (native guarded inverse and the series projector). Let f denote one actual raw fine link direction and c one actual coarse link direction. In the Pauli adjoint basis, for each fixed noncolor row/column, one derivative in fine color a is a stripped matrix times G_a=-2 epsilon_{i a j}; coarse color d similarly. This follows from exact rank-three global SU2 equivariance (previous checker); equivalently it follows from a single differentiated path link on real group profiles. Let a prime on A,T,C denote its fine *stripped* derivative and on B denote its coarse stripped derivative. Write all bare matrices below in their color-free flat spatial/spin coordinates:
```
H_f = sum_v B_v C'_v,
H_c = sum_v B'_v C_v,
H_cf = sum_v B'_v C'_v.
```
The actual mixed derivative of H has **only** the ordered generator G_d G_a, since C_v is fine-only and B_v coarse-only. That order is essential.

## 2. Complete contracted native row derivative

Use independent fine/coarse profile variations first. Differentiate the actual inverse:
```
X_f = -X H_f X,  X_c = -X H_c X,
X_fc = X H_c X H_f X + X H_f X H_c X - X H_fc X
```
where all terms carry their ordered color matrices prior to stripping. The product derivative of A_u X B_u contains exactly
```
A'_u X_c B_u + A'_u X B'_u
 + A_u X_fc B_u + A_u X_f B'_u.
```
There are no terms A_c, B_f, A_fc, B_fc because of the exact native dependencies, and no hood derivative. For a raw F lambda component contract the *output fine color index* with the fine gauge fluctuation color a. The previous exact Pauli identity is
```
sum_a (G_a G_d)_(a b)=0,
sum_a (G_d G_a)_(a b)=8 delta_bd.
```
All terms with A'_u on the left or X_f B'_u die, as does X H_f X H_c X; X H_c X H_f X and -X H_cf X survive. Thus the **entire independent-profile mixed derivative contraction** of this native K_u row equals delta_bd times the following exact spatial/spin matrix:
```
M_(f,c,u) = 8 A_u X [ H_c X H_f - sum_v B'_v C'_v ] X B_u hood.
```
No extra positive/negative phase is inserted; the equation uses the row order in ACTUAL_LOW_CUBIC_TRANSPORT (fixed literal spin/color port; fine color index is on the left). For the companion complex-conjugate particle row use its actual fixed J/spin factor and conjugate these spatial coefficients; the real Pauli matrices G_a are unchanged by conjugation. The other native coarse shear/scale and marked-board terms are not included in this K component.

Native wh_neg and whirl give B_v complementary idempotents, hence B_v H=B_v C_v and
```
B_v (C_v X H_f - C'_v)=0.
```
So the bracket can also be written sum_v B'_v(C_v X H_f-C'_v). This is **not** zero by complementary projections: B'_v can map a complementary output back into the v block. The exact formal identity admits nonzero blocks on arbitrary compatible algebraic inputs. The bundled independent checker multiplies coefficient arrays for commuting nilpotent parameters f,c and expands the inverse by solving H X=1 degree by degree, then compares all six chirality/color contractions to the formula. Nonzero synthetic blocks -100 and -584/49 demonstrate that projection algebra alone would not force cancellation; they are not numerical physical lattice coefficients.

## 3. Direct calculation of the stripped first derivatives

This reduction is executable with the original native operator matrices without introducing a surrogate kernel. For A'_u and B'_u use Tulip/Metro.funde, which selects projector(dome N x) when male=1, otherwise projector(art N j M x), and skewE takes the complement for u=false. Apply the native Operator/Series definition. For any such actual kernel D with flat slack S=1-D^2/256, and exact directional derivative E of D,
```
partial projector(D)[E] =
 1/32 sum_(k>=0) c_k [ E S^k
 + D sum_(r=0)^(k-1) S^r (-(DE+ED)/256) S^(k-1-r) ].
```
The finite sums and geometric derivative estimates justify termwise differentiation in the original spectral-band neighborhood (Lively/skew_s). This is not a new projector or continuum mass gap assumption; preserve the actual dome/art choice on *each* side. Strip the one color generator after differentiation. For the exact dome/art path entries compute E by the oriented link-incidence rule on the original paths, not by assigning a momentum derivative to a single gauge link.

For T'_v the actual derivative of Peaks/Call.cloth is S mosaic' S+(1-S)mosaic'(1-S). The original drag reads weight Rush.wind * tub(brix) times Tulip.track on its declared runD from touch(G,u,i). For each actual positive fine link e, the derivative of the honest track at flat in physical Pauli direction a is n_e(path) G_a, where n_e counts the signed occurrences of that exact periodic raw link. This follows from Tulip/Stem.track_pr and recursion; an inverse step contributes the negative sign. The finite geometric weights and AP seam scalar stay attached to their original spatial matrix slot. Thus mosaic'_e is precisely the same order/path average replacing each track by signed incidence; no new path routing. Derivative sums are justified by the original width and run_len bound. On honest group profiles revI gives the actual second ticket branch; consequently
```
T'_v = -cloth^-1 cloth'_e cloth^-1 lobe(v)
       + (star cloth'_e)(1-lobe(v)).
```
Here the second expression is a full matrix derivative, including adjoint of its real skew color generator; if stripping the generator to write a spatial-only T'_v, its second spatial term is **minus** the spatial adjoint (since G_a^T=-G_a). Finally C'_v=T'_v A_v+T_v A'_v. These expressions and the native flat inverse specify every entry of M_(f,c,u), without assuming equal forward and backward path counts.

## 4. Binding a concrete partial contact to the selected finite-cut source

YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Shell defines physical A F V Y a = F.drape (thaw F ... replica(V) Y a). By Tree/Cut.on_tree/off_tree and Haar.release, an active positive raw e has exactly U_e=exp(colorMat a_e) replica(V)_e. All trunk entries are one, frozen entries held Y. LocalGaussianLaws/Geometry.originLink/register explicitly registers the same active positive link and ColorIndex into the selected Gram. Hence at V=1, a=0, a fixed active direction is exactly a raw left link derivative, not an independently gauge-adjusted field. At finite fixed lattice, all the flat raw links are in the interior of the actual knitHere condition for both fine and coarse perturbations, since folded_W=replica(1)=1 and actual knit uses a positive local log radius. By continuity of original group/forest maps and finite links, there exists a common open neighborhood on which Skye.seine = W exactly. Thus the native graft introduces no derivative on this germ, regardless of the actual fixed graft forest. This does not claim a volume-uniform full-link neighborhood or ignore rare branch changes away from flat.

Use the actual bareStores flat germ of CF/Newt (bare_is_Clear; noFlags), so every tree-free link is active and Frozen is empty. The native Gauge.Color frame is not silently identified with i sigma_a. Colors.lean normalizes its real inner product as -Tr(XY)/2 for SU2. Put O_ac= -Re Tr(i sigma_a colorMat e_c)/2. The two orthonormal bases span the same real Lie algebra; O is orthogonal (including possible orientation reversal). A unit native coordinate then gives sum_a O_ac G_a in the literal fixed color basis of Paper.Index.basis_turn. For literal F^a=Tr(sigma_a U_p)/(2i), its active raw link derivative at flat is O_ac times the signed incidence iota(p,e) of that raw plaquette. The contracted color covariance cancels O exactly, sum_c O_ac O_bc=delta_ab. No additional sign or scale comes from the fixed native physical-color basis.

One need not assume the flat actual E source is isotropic or centered merely by notation. LocalGaussianLaws/Gauged.pushed and pushed_seed give the actual native Rows.move/source intertwining with the same active/frozen register and actual Patch.Branches. Gauged.stays applies to the actual Gram and window/mean under the physical gauge action. At V=1 and Frozen empty the global constant action fixes the source geometry and all tags; hence the actual source vector and blame are invariant adjoint vectors, and vanish. The actual reference center m=-per^T blame is then zero. Gram has color identity, and so C=fog has color identity because each declared panel contains all three colors of each included spatial slot; choose the color-free finite active covariance C_sp. This is the actual finite path-cut, panel-symmetrized covariance, NOT the full-tree covariance. Change.dyed coupling gives physical fluctuation a=beta^-1/2 z exactly in this same germ.

Therefore the coefficient contributed by the product of the *linear raw fine curvature fluctuation* on p and the *mixed independent-profile derivative part of the actual low row* K_u at flat is
```
(beta^-1) sum_(e,e' active positive links) iota(p,e) C_sp(e,e') M_(e',c,u) delta_bd.
```
The output fine row is restricted to the actual current's site/spin slot, and the coarse row endpoint to the desired literal retained slot. Sum over its declared rho,sigma and multiply the actual gamma_rho gamma_sigma gamma_mu in Paper.Step24.current. This is the exact connected Wick contraction of these two Taylor components under the **same selected E Gaussian reference** (center zero and actual covariance); no replacement by a full-tree covariance or by independent link noises. Both factors retain the actual stage geometry. It is a concrete part of the derivative of the true current receiver.

The coarse physical direction also enters replica(V) on active crossing links. In the physical chart derivative of exp(a_e) replica(V)_e there are additional fine-profile derivatives and mixed link derivatives whenever e is on that crossing. The displayed component is the part where the direction acts explicitly on the coarse profile in K while holding the fine profile fixed; the chart chain rule includes those additional terms, layer geometry and correct ordered product on the same raw link. The nonlinear raw F and the actual scalar/board/mark/source factors contribute more terms. No inference of the total physical current coefficient follows from this single evaluated-color contraction, because the reference reweighting adjustment and the residual/score/contact derivatives of ACTUAL_SELECTED_GAUSSIAN_CONTACT must still be included. No physical mass gap, full relative-state approximation or score change is assumed.
