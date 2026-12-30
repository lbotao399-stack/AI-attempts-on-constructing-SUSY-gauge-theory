# Actual weak centered refined Kato and parity-lattice force coercivity up to the native action threshold

Signed /root/u10_sector. Research-only deterministic extension of D01 c389184c and 57de54e9 true centered Hodge force estimate, original a5b actual Bianchi/Hodge, 15f/226c relative native cochain, and f7e actual scalar dual potential. Improves the weak force curvature threshold using the exact selfdual differential constraint and a parity lattice, without asserting sharp discrete Sobolev of arbitrary scalar modulus or controlling its forward second derivatives. Intended ordinary neutral cofactor core application, not a stochastic result.

## 1. Exact pointwise refined Kato on the actual centered gradients
For a real color-valued selfdual or anti-selfdual twoform Bσ at a site, take T_i=C_i Bσ with literal actual centered unitary covariant shift C_i=(S_i−S_i†)/2. On the four-direction tensor of chiral twoforms define D_form(T)=Σ_i ι_i T_i. Its adjoint is the chiral projection of exterior multiplication. The exact exterior CAR and Hodge star give
    D_form D_form†=3/2 I on color-valued oneforms,
because Σ_i ι_i(e_i∧)=3I on oneforms and Σ_i ι_i*(e_i∧u)=0 (Hodge complement omits i). Thus orthogonal projection onto its kernel is P=1−(2/3)D_form†D_form. For any real unit chiral twoform n (including color), define P_n(T)_i=<n,T_i>. For any real 4-vector a, ||ι_a n||²=|a|²/2 exactly: a real selfdual or anti-selfdual twoform satisfies it componentwise in each color. Hence
   ||P P_n† a||²=|a|²−(2/3)||ι_a n||²=(2/3)|a|² .
In particular ||P_n T||≤sqrt(2/3)||T||+C||D_form T|| pointwise, with no restriction that T be an ordinary derivative of a smooth section. Actual d_c† Bσ=−D_form(T) (centered shifts anti-Hermitian). Use n=Bσ/|Bσ| where nonzero, otherwise choose arbitrary unit chiral form, not a physical field choice.

Let f=|Bσ|, a=S_iBσ(x), b=S_i†Bσ(x), u=Bσ(x), J_i=(S_i−I)†(S_i−I). Unitary transports give centered scalar derivative (|a|−|b|)/2. Exact a+b=2u−J_i u, a−b=2T_i. If |a|+|b|>0,
  |C_i^{scalar} f|=|<a+b,T_i>|/(|a|+|b|)
     ≤ |<n,T_i>|+||J_i u||.
Indeed 2|u|/(|a|+|b|)≤1+||J_i u||/(|a|+|b|) and ||T_i||≤(|a|+|b|)/2, so each of the two correction terms ≤||J_i u||/2. At u=0 the same bound with just the error holds; if denominator zero scalar difference zero. Therefore on the true lattice
   ||C^{scalar} f||₂ ≤ sqrt(2/3) ||C Bσ||₂
               + C (||d_c†Bσ||₂ + (Σ_i ||J_i Bσ||²)^1/2).          (1)
This is the centered refined Kato estimate for exact covariant shifts. It does NOT assert refined Kato for arbitrary forward finite differences of a nonsmooth modulus.

## 2. Exact parity-lattice potential paying centered scalar energy

Let X be a compact actual chiral color twoform cutoff on a true lift, extended by zero. Its true forward covariant G_X→0 and ||X||₂ bounded. For each of 16 parity classes p mod2 in ℤ⁴, let X_p restrict to parity. Adjacent parities related by one true unitary shift: difference of their squared ℓ² norms bounded by C||X||₂||D_i X||₂, since transport preserves site norm. Thus each ||X_p||₂²=||X||₂²/16+o(1) uniformly. Let W≥0 true scalar supported on the actual compact lift with ||W−|X|||₂=o(1), ||W||∞=o(1); then ||W_p||₂≤||W||₂/4+o(1). On each parity sublattice identify x=p+2y, apply actual sharp dual potential f7e (or the weak-cap orthogonal estimate07aeff) to its compact scalar g_p. The ordinary forward energy on that rescaled integer sublattice is Σ_{x∈p,i}|g(x+2e_i)−g(x)|². Summing parities gives exactly FOUR times full centered scalar energy ||C^{scalar}g||₂² (shift counting):
  Σ_x W(x)|g(x)|² ≤ [ C_S||W||₂+o(1) ] ||C^{scalar}g||₂².           (2)
Here coefficient before step2 sum is ≤ C_S||W||₂/4+o(1), so no loss. We will use g=|X| only. No claim that centered scalar operator is coercive on arbitrary parity-dependent functions absent this true potential distribution. No alias or continuum interpolation of the actual covariant field.

## 3. Actual weak local force failure yields 3π chiral margin, not 2π

Use exact geometry of57de localized force with untouched original admitted exterior: compact χB, χ=1 on genuine padded core H, true support radius C R, Lipschitz C/R, total true shell curvature energy o(1), all actual required hull weak δ_H→0 and bounded total T. Write X=χB, G=||∇_S X||, Xσ=χ Bσ, T_core≥t_*>0. Compact Poincare gives G≥c/R. Suppose actual original Wilson force on true cutoff hull has norm o(R^-1). Then dχ=o(R^-1). The NONsharp original a5b Hodge/Bianchi as8a gives G²≤C(||χF||²+dχ²+δ_H T+δ_H²T)→0. The exact centered refinement in57de §§1–2, on this SAME true field and cutoff, supplies
   ||d_c† Xσ|| + ||d_c Xσ||=o(G),
   Σ_i||J_i Xσ||²=o(G²),
   G_σ² ≤ 2√(2/3) Σ_{true hull} |Bσ| |Xσ|² + o(G²),
   G_+²+G_-²=G² .
These are **actual** c389 midpoint curvature cubic constant and true cutoff errors, not a different continuum Hodge form. In particular the cubic coefficient is 2√(2/3) from the three-color determinant, not a new adjusted fitting constant. Take W=1_hull |Bσ|, true support same larger compact lift. Since χ=1 on core and true remaining shell energy o(1), ||W−|Xσ|||₂=o(1), sup W=o(1). Use (2) with g=|Xσ|; then (1) gives
 Σ W |Xσ|²≤[C_S||W||₂+o(1)] [(2/3) G_σ²+o(G²)]
because ||C Xσ||²≤G_σ² and all stated defects o(G). Since 2√(2/3) C_S=1/(2π), combining with exact cubic yields
   (1−||W||₂/(3π)+o(1)) G_σ² ≤ o(G²).                            (3)
If both actual hull chiral norms <3π−fixed margin, sum σ to contradict G>0. Thus a true deterministic local force lower c/R² follows under a measured two-chiral 3π margin, extending earlier57de's 2π. Actual weak δ→0 essential for centered error and parity equality, not claimed at fixed cap.

## 4. Index-neutral relative surgery and larger weak subcritical threshold

Suppose in addition actual admitted U' agrees with U outside changed region and has negligible curvature action throughout genuine relative H (e.g. exact small-total-shell critical gauge cutoff removing core and agreeing with exterior, as acb/3248 with real margins). All weak cutoff hull conditions as §3, total fundamental energy of U in it E≤E0<2π², with strict gap. Under hypothetical force failure previous G→0 implies G_H→0 since χ=1 and remaining shell T=o1; likewise G'_H→0 by negligible energy. Actual15f local native Chern therefore gives
  |ν(U)−ν(U')|≤T_H/(4π²)+o(1)≤2E0/π²+o(1)<4.
Use actual native adjoint index∈4ℤ for each true admitted trivial-center array. Hence relative integer J0. Now15f also gives actual raw chiral balance in I, and true shell o1 extends balance to cutoff hull. Each chiral norm²≤4E0+o(1)<8π²<9π². This is a strict margin below (3). Therefore the original true force event follows for every such weak core below 2π²−fixed margin (rather than only π²), without assuming relative J0 or force-small a priori. The equivalent no-gradient clover formula226c is also valid but not needed here.

If actual local core contains a localized neutral nearzero vector of native height d_native=o(R^-1) with tail outside R/4=o1, then D01 5c9 same original cutoff and c97 arbitrary nearzero extension proves positive core T margin (same commutator plus d_native), so it supplies the nontrivial core hypothesis without an extra lower action assumption. This extends the original exact-zero argument to actual nearzero. In ordinary opposite-pair cofactor measure, the deterministic high-action placement would require threshold64π²/45≈14.04 (no charged a² factor); one can now choose E0=15 between that and 2π². However this note does NOT derive that ordinary normalized source, force Fisher under its neutral low-shell coefficient, actual weak localized nearzero class prevalence or shell occurrence. Precisely these remain needed to eliminate actual ordinary localized low-shell. The stronger full fixed cap f7e result is different and lower threshold. No score.
