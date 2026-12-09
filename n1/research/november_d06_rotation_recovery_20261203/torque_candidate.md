# R102, original Wilson mass: projector displacement, two endpoints, exact contact budget

**Scope.** Issue #300, D06, PR #303 at bd59a45a1b48d021b885cb7f7d531001a2894a89. This is the original Wilson--Majorana signed measure with its full mass source, physical compact links, 4 spins, 3 adjoint colors and original seam. The displacement source is the Wilson application (29)--(31) of `n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md` (blob c0622959cf28b586e86b71bf18abdea4ca146998 @20c81a7a584bd7bbb7f075150311114b44cb6b7f). The gauge variation in its (4) and R81's exact improvement of its gauge tensor are not changed below. This neither bounds the physical intermediate angular mass covariance nor proves restoration of rotations. No Codex/GitHub writes.

## 1. Match the scalar mass contact without assuming the point-split fields equal the site field

Write A=4+m, P_x the projector onto all twelve components at site x, and
```
D=A I-H,  H=sum_e H_e,  H_e=P^-_ν T_e+P^+_ν T_e†,  P^±_ν=(1±γ_ν)/2.
M(J)=-λᵀ C J λ/2,    q_x=M(P_x),   h_e=M(H_e).
```
These marks are derivatives of the actual Wilson exponent (- sign), not the inverse trace on vacuum-zero histories. Connected expectation means the logarithmic derivative of the *one* original partition polynomial. The local marks do not depend on the introduced source. For a positive bond e=(x,ν)→y define
```
B_{νx}=(H_(x,ν)+H_(x−ν,ν))/2,   B_x=sum_ν B_{νx}={P_x,H}/2.
```
Here B is a fermion hopping matrix, **not** R81's gauge-stress correction. The extra spinor generator
```
K_ν=P^-_ν T_ν−P^+_ν T_ν†+γ_ν = ∇^c_ν−γ_ν ((T_ν+T_ν†)/2−I),
K_{εν}={ε,K_ν}/2.
```
is a different, explicit local change of Grassmann coordinates; do **not** substitute it in the old stress formula leaving the breaking unchanged. The difference from the existing transformation is an exact, purely fermionic change of variables, including its own action variation. The formal second-difference stencil does not imply it is small on rough fields. Using charge transpose J(X)=C⁻¹XᵀC, J(γ_ν)=−γ_ν, J(T_e)=T_e† and [T_e,γ_ν]=0, gives J(K)=-K, also for K_{εν}, and tr K_{εν}=0. The diagonal γ piece is essential for cancellation on a covariantly constant field, and has zero trace. This algebra works for the complex spin space of the original Pfaffian: no unitary or hermitian change of field is required. The change is gauge covariant and retains the seam.

For an arbitrary site test f, its mass source variation is precisely
```
δ_λ M(f)=M([f,K_{εν}])
         =sum_(e=x→y along ν) (f_x−f_y)(ε_x+ε_y)h_e/2.
```
The diagonal γ piece commutes with f. The additional variation of the original fermion exponent relative to the old spin transformation is M([D,K_{εν}−{ε,∇^c_ν}/2]); this term and all new source contacts are kept. The gauge part and original link-dependent measure factors are unchanged. Thus there is a direct microscopic link between Wilson hopping insertions and true local mass contacts, rather than a presumed point-split normalization.

## 2. Exact double-source EOM and no hidden normalization contact

For any charge-self-transpose source deformation D' and any x, even at a held-field Pfaffian zero, Grassmann scaling λ→(1+tP_x/2)λ proves the undivided identity
```
∫ M({P_x,D'}/2)e^S = 6 ∫ e^S,    S=-λᵀCD'λ/2.
```
The Berezin Jacobian is 1−t tr(P_x)/2, tr(P_x)=12. Multiplying by the same gauge weight, integrating and normalizing only by the complete nonzero partition proves the corresponding ensemble identity. Let C_JK denote the connected covariance of M(J),M(K). The resulting first and second variations are
```
〈M(B_x)〉=A〈q_x〉−6,
C_Bq(x,y)=A C_qq(x,y)+δ_xy〈q_x〉,                          (1)
C_BB(x,y)=A² C_qq(x,y)+A δ_xy〈q_y〉+〈M({P_x,B_y}/2)〉.    (2)
```
For (1) take D'=D+sP_y and note B_x=A P_x−{P_x,D'}/2+s δ_xy P_x. For (2) take D'=D+t B_y; the explicit extra s-term is now t{P_x,B_y}/2, then use (1) transposed. This differentiates the entire normalized expectation, including both insertions' connected subtraction. It does not exchange the order of conditional normalization and gauge averaging. A change to the local mass is the original scalar source, not a signed-ensemble covariance of only the divided q(U) scores. No compressed bond mark or new reflection positivity for it is assumed.

The anticommutator in (2) is B_y/2 at x=y, one fourth of each joining H_e when x≠y is a neighbor (parallel bonds counted separately), zero elsewhere. Its sum over neighbors is B_y/2. Thus beyond nearest neighbors the two transfer channels agree pointwise after rescaling by A². More particularly take the R101 properly hypercubic averaged angular test φ=ψbar, so φ(0)=0, the cubic jet is zero, and all eight nearest-neighbor values coincide. With anchor y and R101 normalization there is an *exact* contact payment
```
a⁻² Σ_x φ(a(x−y)) [C_BB(x,y)−A² C_qq(x,y)]
     = [φ(a e₁)/(2a²)] [A〈q_y〉−6].                        (3)
```
In a wrapping torus use the same periodic test (or a test supported inside the physical half-period), with the stated equality of the eight shell values. The right side costs O(a²(1+|〈q_y〉|)) for a uniformly C⁴ profile, hence O(a² poly(β)) in the selected negative strip by the prior one-point mass-mark bound (R87 and compatibility at complete one-point order). No rotation symmetry of the original measure, direction-by-direction bound on 〈h_e〉, or scalar source/contact smoothness of the signed measure was used for this shell collapse. A is bounded away from zero in this strip. For a general unaveraged test keep the eight separate contact coefficients; do not use (3). If a chosen angular test has support away from zero the RHS vanishes identically for sufficiently small a.

## 3. What survives in the rotation Ward equation

In each direction there is a site-centered hopping tensor with diagonal components M(B_{νx}), their sum M(B_x). Remove its site trace via Z_{νx}=M(B_{νx}−B_x/4); Σν Z_{νx}=0 identically. For low bond-midpoint Fourier modes k_ν≠π the pairing of a bond test g(e) with h_e can equivalently be paired with M(B_{νx}) using site multiplier 1/cos(k_ν/2) (duality of averaging the two end tests). In particular constant ε gives a mass-gradient source multiplier −2i tan(k_ν/2) in place of the continuum derivative (convention f=e^{ikx}, f_x−f_{x+ν}); no high-frequency inversion or smallness for Z follows. A rigid angular test has different directional coefficients, so it also couples to Z as well as the *full* bending, measure and commutator terms of the modified Ward identity. Hypercubic symmetry need not annihilate a traceless tensor at a momentum of unequal nonzero components.

Thus the scalar trace's full finite-cutoff matching and its contact remainder are paid in the real physical scale (3). The bulk physical angular covariance is *unchanged*, not improved, by this equivalence: an o(1) bound for the normalized angular projection of C_BB is equivalent to the missing one for C_qq. A proof via E14 would still have to estimate/cancel the directional traceless hopping insertions against the gauge force/Bianchi, antisymmetric stress, and modified fermionic breaking terms with the actual q spectator. The new generator is obtained by adding a Grassmann EOM; it cannot supply any of these bounds solely by algebra. This is not a Wilson counterexample, score change, new G, step to overlap, or unconditional solution of the two-power gap.

## Independent exact replay scope

`verify_torque_projector.py`: modular exact arithmetic over F_101 on a 3×2×2×2 torus, 288 original spin-color components, nonconstant signed proper SO(3) permutations (admitting SU(2) lifts), temporal AP spinor seam, full Clifford/charge matrices, m=−1/7. It verifies the four charge-skew generators and full mass-commutator identities and the contact formulas including diagonal. This is an algebra/sign check, not a floating-point or positive-ensemble bound. The undivided Berezin derivation, not modular division at a fixed invertible matrix, justifies the formula at physical Pfaffian zeros.

Lean 4.36.0/mathlib successfully checked `WilsonTorqueContact.lean`: noncommutative projector incidence at the central site, its complementary shell, and the finite constant-shell summation. This is supplementary algebra; it does **not** mechanize Berezin integration, the E14 Ward identity, the whole Wilson model, or its unknown decay estimate.
