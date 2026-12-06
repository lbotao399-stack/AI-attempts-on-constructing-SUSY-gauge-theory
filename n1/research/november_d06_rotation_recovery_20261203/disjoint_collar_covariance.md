# Disjoint-collar reduction of the actual lifted mass Hessian gauge covariance

D06 Issue #300 / PR #303, input adb43acec9f5d78c71568dc415d4ae0d66a970c5, [frozen_loop_rotation.md](frozen_loop_rotation.md) H3. Human Renko6626, native Astra astra_measure, separate counterexample review, root replay. No Codex. Original fixed compatible period strict-subpole Wilson–Majorana law with actual positive lift, not tuned or all mass.

## Complete gauge read localization

Fix a tag τ (translated/proper-rotated native tiling), L≤2√β. The source pin is PR53 548321c0d44bf166c895ad11d69bf25978425a54, critical_mass_subpole_signed_chessboard.md (2)–(5) and critical_mass_gapped_comparison_seams.md: all-field gap O(β^-1), positive Pf orientation and scalar alarm prefactor, site-diagonal H with hard local mark read confined to internal links of the complete native marked box. K=D+H has bounded stencil, q_x=½tr G_xx, G=K^-1, with uniform O(1) site-block bound B2 in spectator_contact.md. The covariance here is under the *whole tagged all-AP mixture* of H3.

Active cube A_x(R) contains all links both of whose endpoints lie in torus max-norm cube of radius R about x. Keep these link variables and reset complement to I in fixed chart. If two fields agree on A_x(R), all matrix blocks coincide inside radius R−CL−2; difference supported on both rows AND columns outside that inner cube, with norm O(1), including every native box touched by changed links. Native weighted finite-range inverse estimate on all fields gives ||P_x G P_out|| and reverse ≤Cβ exp[−c(R−CL−2)/β]. Two arms of the resolvent identity yield
```
|q_x(U)−q_x^R(U_A)| ≤ C β² exp[−2c(R−CL−2)/β].                 (Q1)
```
Here q_x^R evaluates the original tagged lift operator on the reset full configuration, remaining uniformly bounded. Gauge-average the cylinder over endpoint site transformations; original scalar q_x invariant, same uniform error. Translation and proper rotation covariance under the tag follows by equivariance of cube, identity reset, and gauge average. AP seam sign representatives can move by site sign conjugations; closed scalar trace invariant. At R=C_p β² (rounded), R/N→0 and after total physical mass Hessian factor a²V²=O_P(N⁶) (V=N⁴), error O_F,P(a^p) for any prescribed p by choosing C_p. Not a fixed-R statement.

## Actual two-patch conditional odds

Take two active cubes A,B far enough that all affected row/column sets S_A,S_B are disjoint with distance d, no common Wilson plaquette or complete native alarm box read. Affected sets include endpoints of active links and all sites of every native box whose mark reads any such link, r_i=rank(P_i)=O((R+CL)^4). Condition on τ AND all exterior links, reset active variables u0,v0 (identity), and write
```
K(u,v)=K00+E_A(u)+E_B(v), E_i=P_i E_i P_i, ||E_i||≤C.
```
This is exact even when the hard mark changes discontinuously: complete local read sets are disjoint. Wilson Boltzmann factor and det(I+λ A_alarm)^1/2 prefactor mixed cross ratio cancel exactly. Positive oriented Pfaffian cross ratio squared is det K_uv det K00/(det K_u0 det K_0v), since Pf(CK)^2=det(CK) and constant cancels. Let M_i=I+G00,ii E_i. Its inverse on S_i is I−G_i0,ii E_i by resolvent, norm≤1+Cβ. Compression by Sylvester yields block diagonal M_i and offdiagonal G00,ij E_j, whose norm ≤Cβe^-cd/β by weighted gap CT (distance-to-set conjugation in ℓ², no site count). The determinant quotient becomes det(I−X), where
```
X=M_B^-1 G_BA E_A M_A^-1 G_AB E_B, ||X||≤Cβ⁴e^-2cd/β .
```
For ||X||≤1/2 trace log series yields absolute log determinant ≤2 r_B ||X|| (real log absolute determinant via Re trace); reverse block elimination permits min rank. Positivity of oriented Pf ratio means its real log is bounded by η=C min(r_A,r_B) β⁴e^-2cd/β. No gap-assuming path interpolation needed. Therefore conditional density of active u,v relative to the product of reset reference Haar-normalized densities w(u,v0), w(u0,v), lies e^{±2η} (pointwise cross ratio e^{±η} and normalization). For bounded functions f(u),g(v) with sup≤B, direct fg and marginal-product comparisons give
```
|Cov(f,g | τ,ext)| ≤ 3 B²(e^{2η}−1).                            (Q2)
```
This is the actual uniform conditional estimate, not unconditional mixing. Law of total covariance retains Cov(E[f|τ,ext],E[g|τ,ext]), including tag dependence.

## Localize exterior means to annular collars

For active A retain a concentric outer cube with radius 2R+C'L+O(1) (choose C' large enough to contain every complete box/plaquette touching A). Compare two exteriors agreeing on collar outside A; both use same active reset. E_A(u) identical for both, Wilson and alarm scalar odds relative to reset identical. Baseline matrices differ only outside outer cube minus CL halo. Two CT arms bound compressed G_AA difference by Cβ² exp[−2c(R−O(CL))/β]. Relative determinant odds quotient is det(I+M_1^-1(M_2−M_1)); norm of perturbation ≤Cβ³e^-2c(R−O(CL))/β, hence positive log Pf quotient costs η'=C r_A β³e^-2c(R−O(CL))/β for small norm. Normalized conditional densities compare e^{±2η'}, conditional mean of q^R differs by ≤B(e^{2η'}−1). Define m_x^collar by holding precisely the retained annular links, resetting beyond outer cube to I, integrating active links in the original positive lift with that canonical exterior and same tag. This measurable bounded cylinder may be gauge-averaged by comparison to actual covariant conditional mean; only the retained reads are needed.

Take far threshold 8R (for large β, R≫L, hence full outer cubes disjoint and all row collars and marked reads separated). In two-patch product comparison the A reset reference holds B at v0; this does not change A collar. Combining Q2 and the single-patch collar bound approximates actual conditional means by m_x^collar,m_y^collar uniformly, both expectation and covariance errors exponentially small. By total covariance and Q1,
```
Cov_μ̄A(q_x,q_y) = Cov_μ̄A(m_x^collar,m_y^collar) + O(poly(β,R)e^-cR/β)
```
for far pairs, with μ̄A same tagged lift on both annuli, not two independent marginals. No conditional-to-unconditional mixing inference. At R=C_pβ² error after a²V² is O(a^p).

## Near covariance isotropic contact and exact remaining gap

For near pairs use symmetric hypercubic torus max-norm cutoff |h|∞≤8R and shortest lifts with ties averaged. The full mixture covariance K(h)=Cov(q_0,q_h) is bounded by constant from native all-field site blocks, symmetric and proper-hypercubic invariant. Hence truncated moments of absolute K are O(R^{4+j}), j=0,2,4 (no decay premise). Paired Taylor through degree 3 as in H3 gives isotropic a^-2 diagonal term and scalar second derivative term; guarded fourth/second-order cubature absorbs these coefficient costs. Remainder O_P,F(a² R⁸)=O(a²β^16). Together with H3, full original signed physical-scale Hessian angular defect equals that of
```
a² Σ_{dist∞(x,y)>8R} F(ax,ay) Cov_μ̄A(m_x^collar,m_y^collar)
```
up to O_P,F(a²β^16)+O(a^p). This is an actual reduction to bounded disjoint annular cylinders with shrinking physical halo, not proof of their unconditional covariance or D06. One-point B1 convergence only gives slow O(β^-1/16) and cannot pay a²V². Fixed-offset global entropy/Maxwell local law is not β-growing-patch or long-distance mixing. Owner compact-band pressure concentration is a different spectral average. No tuned mass/volume theorem.

PR274 reset_mobius_forward_moment.md at 90221ac0d9da653c999837a8656c6bea3c8ad02c treats actual generated conditional RG forward scores, not this original unblocked positive lift, no claim on #138/C15 or generated analytic source domain. Scope is only D06 strict-subpole scalar Hessian.

