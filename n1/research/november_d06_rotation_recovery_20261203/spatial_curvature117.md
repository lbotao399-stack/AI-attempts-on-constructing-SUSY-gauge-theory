# R117 — the spatial–spatial native fermionic curvature force is an exact fixed-degree one-sided site insertion

Issue #300 / PR #303 D06; human Renko6626; native Dot Astra research lane; immutable input `43d94fd18262b44bb010bc505b5ba36d02b9b74c`. Original Wilson–Majorana only, no Codex/new route. This is an isolated actual hard-window result for the curvature part of (T^f_{sj}) when the two indices (s,j) are spatial relative to the native clock (\tau). It is not the full spatial kinetic stress, full symmetric E14, or any soft/physical angular estimate. Separate review required.

## 1. Native force replacement and exact chronology

Use actual E14 `covariant_translation_stress_dec09.md` blob `c0622959cf28b586e86b71bf18abdea4ca146998`, Eqs.(6),(29)–(31): at the positive spatial stored bond (e=(x,s), y=x+s), with
```
 ξ_e = F_(js)(x) − Ad(U_e) F_(js)(y),
 X_ξ = Σ_a ξ_e^a X_(e,a),   X_(e,a) U_e = T_a U_e ,
 F_(js)=(1/8) Σ_clover (U_p−U_p^-1), T_a=−iσ_a/2,
```
the fermionic curvature term is −Q(X_ξ D_W)/4, where Q is the actual Majorana charge bilinear. If s=j then ξ=0 exactly. If both indices are spatial and distinct in the native clock (\tau), ξ is a bounded fixed-degree real spatial-link polynomial (with adjoint color transformation at x), supported on a fixed finite same-slice stencil. There are no temporal clover faces in it. The exact R116 native Haar proof `fermion_stress116.md` blob `9e596893d82c9b2b042393efe0a6ad689a0c2fde`, §4, shows the edgewise divergence (sum_a X_{e,a}ξ_e^a=0), including transport of the endpoint curvature. Before gauge fixing, original undivided Haar integration by parts therefore gives
```
 <−Q(X_ξ D_W) O/4> = <β (X_ξ E) O/4> − <X_ξ O>/4 ,
```
with original gauge action exp(−β E), arbitrary complete Grassmann/gauge spectator O, and actual contact. This is an original finite integral identity, including zeros of the held Pfaffian; no division by a fixed-configuration Pfaffian. The contact is zero for disjoint read stencils.

Fix the true positive stored spatial link e at a native time slice t; temporal gauge on just the two adjacent cuts, seam/holonomy retained at a vacant exterior cut. Use the **chronological** earlier-left convention of the original `all_slab_majorana_transfer.md` blob `e43f6139774cd87ca54f764fa8f9705667c8726c`, (6)–(9),(11),(14), and `source_transfer_theorem.md` blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`, (8),(19)–(24). Its unchanged site multiplier is C=vFκ=JJ*, electric convolution K, original midpoint X=K^(1/2) C K^(1/2), site T=J* K J and Y=J* K^(1/2). On each cut the scalar kernel is the original (k(g,h)=prod_eexp(β,mathrm{Tr}(h_e g_e^{-1})/2)), where g is earlier and h later; use its original source-independent normalization. Set D_a=X_(e,a) acting at the current slice throughout. On a real compact group D_a is Haar-skew, commutes with K (central convolution), and has exactly these marked-kernel identities:
```
 D_h k(g,h) = kernel(−K D),       (later variable)
 D_g k(g,h) = kernel(D K).        (earlier variable)
```
For the first, integration by parts moves D from right spectator to later kernel, with a minus; the second simply differentiates the earlier output of the chronological kernel. These are not signs from the fermion time order.

Varying the original spatial link e changes precisely its site spatial plaquette weight v and the temporal plaquettes containing that stored edge in the previous and next cuts. Differentiation of their original gauge-covariant expressions commutes with subsequently fixing temporal gauge (the varied link is spatial, the temporal gauge frames do not depend on it). Hence the true local gauge factor gives exactly
```
 β X_ξ E = −X_ξ log v − Σ_a ξ_e^a(D_a log k_- + D_a log k_+) .
```
Here D_a is on the later variable of k_- and on the earlier variable of k_+. No fermion site derivative is included in this Wilson gauge energy mark; it is the true replacement after Haar IBP.

Let M_a be real multiplication by ξ_e^a and let g=X_ξ log v, a real gauge-invariant fixed-degree spatial scalar with norm polyβ. In the chronological two-cut block K_- C_t K_+, the lower-force mark has kernel (−K_- D_a) M_a C K_+, while the upper-force mark is K_- M_a C D_a K_+. Restoring the minus signs of the gauge force, the site scalar term and overall E14 factor 1/4, the complete gauge-force replacement is therefore
```
 K_- S_x K_+ ,
 S_x = [ Σ_a (D_a M_a C − M_a C D_a) − g C ]/4
     = V_x C + C V_x* ,
 V_x = [ Σ_a D_a M_a − g/2 ]/4 .                    (A)
```
In D_a M_a the order is composition, not simply the derivative of the coefficient. Its adjoint is −M_a D_a; M_a and g commute with C (scalar gauge multiplication). The edgewise divergence-free identity indeed says Σ_a D_a M_a=Σ_a M_a D_a on the common smooth domain, but (A) is written in a form which keeps the exact placement and holds even before using the cancellation. The complete sum V_x is invariant under the original combined gauge–Fock action: both derivative and coefficient carry matching adjoint transformation at the same beginning endpoint, g is invariant. No separate colored insertion has been projected onto the Gauss subspace. The full positive physical transfer restricts only after the complete insertion. S_x is Hermitian. The previous/next cut signs in (A) are opposite; erroneously using the later-argument derivative for both cuts would produce the wrong Hermitian site insertion.

## 2. Actual hard bound on this site force

In (A) V_x is a real skew first-order local differential part plus scalar multiplication, with fixed-degree bounded local link coefficients and fixed Haar derivative support, polyβ on the common calendar. This falls directly in the R116 general one-side class, `hessian_candidate116.md` blob `08adb4dee4839c4e14df91edc954df05e4445e87` §4 (no rational inverse-electric needed). More explicitly,
```
 a_x=J^-1 V_x J,  b_x=K^(1/2) V_x K^(-1/2),
 h_x=J^-1 S_x J^(-*)=a_x+a_x*,
 Y* a_x=b_x Y* .
```
The unbounded differential operator expressions use the common finite-Peter–Weyl/smooth core and actual fixed local spin moments, not an inverse applied to an arbitrary gauge-analytic multiplier. R116's positive two-placement difference controls both the hard self paired arcs and D_h=c_hh(0)−c_hh(1) for normalized real spatial profiles. Its two commutator rows are genuinely local here: b_x has finite rep-degree coefficient bandwidth and fixed raw derivatives, acts only on its own finite gauge link support and no Fock coordinates; a_x has exactly that differential principal part plus the R113 exponentially local relative coefficient G_D and the fixed gauge scalar coefficients. Distant [a_x,a_y*] and [h_x,h_y] cost polyβ exp(−c dist) by R113 relative derivative locality and even CAR commutators, near terms by fixed local Casimir and relative coefficient norm. Thus both the positive hard symbol and first-difference form cost polyβ per normalized real spatial profile, uniformly volume, on the original signed-normalized ordinary physical trace. For complex transverse p use the real cosine/sine splitting and R114 ordered mixed paired arc, including the summable equal-time commutator; no assumed compressed-law positivity or separate temporal/spatial reflection is required. The normalized soft-grid measure for |p|≤C W, W≥c/N is O(W³), giving the desired isolated hard-plane lattice L¹ price.

## 3. Literal disjoint products and true contacts

For two spatially disjoint enlarged original stencils, the raw ξ and site scalar g read disjoint spatial links and the derivative kernels act on disjoint stored links, even when the two original time stencils share a cut. On a shared cut the original independent marks differentiate their own electric factors exactly (no same-edge contact). When the central slices differ, the completed invariant insertions (A) sew in chronological order, including adjacent centers. When the center is the same, the literal joint mark is the full four left/right placements
```
 S_xy = V_x V_y C + V_x C V_y* + V_y C V_x* + C V_y* V_x* .
```
Indeed any derivative D_x acts on no raw coefficient M_y,g_y in the disjoint case and vice versa. Moving the lower/upper derivatives to the central C by the same marked-kernel identities gives the simultaneous operator placements, not the guessed square of S_x. The scalar coefficient terms are included since each was split symmetrically only as addition to V_x. One may use exterior Gauss projectors only on the whole invariant site map, not each colored raw factor.

Because [V_x,V_y]=[V_x*,V_y*]=0 at disjoint supports, the exact same-site relative insertion differs from the ordinary product h_x h_y by [a_y,a_x*] (or the opposite ordering's analogous far commutator). This has the exponential summable row priced above. At nearby/overlapping enlarged stencils retain the actual original literal gauge-force product or original EOM contact. Its absolute expectation is polyβ by the original signed TV and fixed-degree compact-link polynomials; the corresponding h products are bounded by fixed local relative derivative moments. The native Haar EOM difference between original curvature bilinear and gauge force is only the explicit X_ξ O/4 contact, zero for disjoint read stencils and bounded for overlaps by the R116 actual finite local source/derivative bounds including the Grassmann degree. Applying the replacement to both factors uses the original differentiated spectator on each occurrence; no product of two EOM-replaced maps at overlap is assumed. Centering adds no far term because the exact one-mark means agree. These give an absolute fixed-clock summed contact price polyβ||φ||², hence the complete actual original isolated curvature self hard lattice L¹ O(polyβ W³).

There is a useful mixed-contact version, needed for the true spatial fermionic row rather than isolated self spectra. Suppose another native source at a disjoint enlarged spatial anchor y has an exact even single-site insertion C[O_y]=Y_y (and its own true literal contacts), with a relative h_y=J^-1Y_yJ^(-*) admitting bounded exponential relative locality (or fixed-order local derivative moments and similarly local coefficients). This covers the actual fixed-degree same-slice coherent even mark types only when their independent source maps have been established. The literal product with the gauge force above, at the same central clock, inserts
```
 V_x Y_y + Y_y V_x* .
```
The raw derivative kernel is unchanged; the full marked site density Y_y replaces C before sewing, and disjoint support means no derivative hits O_y's raw gauge coefficient. Its relative difference from h_y h_x is exactly [a_x,h_y], exponentially summable by the same relative localization/derivative form rows. At differing centers, completed maps sew with disjoint coefficients/links even on shared cuts (a mixed multicut mark requires its actual placement checked first). Overlapping original source contacts retain their actual local source bounds, not a product of reduced operators. The R114 ordered mixed arc then gives hard lattice L¹ of this cross covariance whenever h_y's own self D_y is paid, by Cauchy–Schwarz on the soft transverse grid and the just-priced local mixed commutator. This statement is not a claim that every yet-unpaid native spatial kinetic or reverse row source has such a map. It supplies the actual spatial-row fermionic curvature and mixed contacts subject to the explicit second source hypotheses.

The remaining complete E14 hard tensor also needs all other actual source maps and overlapping component contacts; physical far angular, noncontact Ward, tuned mass and D10 remain unpaid. No score/G/route change. Finite symbolic and Lean evidence appended after replay; analytic original transfer and continuum not formally certified wholesale.

Native author verification:
```
ROOT="$PWD"; cd lean-tools/audit
export PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH"
lake env lean -t0 -DwarningAsError=true "$ROOT/r117_research/SpatialCurvature117.lean"
cd "$ROOT"; python3 -I -B r117_research/verify_spatial_curvature117.py
```
Both exited 0. Lean: 5 finite declarations with only propext, no sorryAx. Exact Python: 180 native rational SU(2) full plaquette derivative/divergence/direction controls in a transverse plane with a native clock, 68 ordered finite sewing/contact controls including the wrong same-sign negative control and non-product Fock site density. These certify finite algebra only.
