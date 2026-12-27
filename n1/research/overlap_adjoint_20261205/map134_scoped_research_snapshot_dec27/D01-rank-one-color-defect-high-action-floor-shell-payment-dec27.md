# Near real-rank-one color low modes require a high local action; b>2 rare class paid without coarea

Signed 947_breaking_scope, Dec27. New actual fixed-cap strengthened curvature/action estimate, plus exact shell-specific regularization that handles any source-weighted cluster class with rarity exponent b>2 without moderate (A). This covers a sharply defined compact near-rank-one low-mode guard (and conditional IMS localization), not all projected-link rank defects or broad opposite partners. Original p0 fixed. No grade.

## 1. Refine the accepted fixed-cap inequality by actual spin-color wedge

Use independent ACCEPT constants of D01-fixed-cap-sharp-curvature-kinetic-explicit-constants-dec27.md: ε=1/60 adjoint chord, f*=4asin(1/240), W=<ψ,Wψ>, H4=||ψ||₄², F2=||F||₂ on actual compact support + fixed plaquette buffer, M≤f* sqrt6 F2 H4. H_W² sign expansion and all endpoint/odd terms identical to prior note. ψ pure chirality, quaternionic spin-color components ψ_x^a, real color Gram P_x^{ac}=Re<ψ_x^a,ψ_x^c>. Define
 D_col(ψ)=Σ_x[(|ψ_x|²)^2−Tr(P_x²)]=2Σ_{x,a<c} (|ψ_x^a|²|ψ_x^c|²−Re<ψ_x^a,ψ_x^c>²),
 d_col=sqrt(D_col)/H4.
Zero iff at every occupied site spin-color components lie on common real quaternion line (color rank≤1).

Refine ONLY leading same-site clover expectation of E_spin, retaining all fixed-cap shifts/Lie remainders as in prior derivation. For any γμγν skew-Hermitian unitary on chiral block, adjoint color generator antisymmetric with two entries ±1, corresponding leading expectation =±2 Re<ψ^a,γμγν ψ^c>; its modulus ≤2 sqrt(|ψ^a|²|ψ^c|²−(Re<ψ^a,ψ^c>)²), by subtracting real parallel component (skew real expectation zero). Sum square over six planes and three color generators gives ≤24Σ_{a<c} wedge²=12 D_col(x). Cauchy against same oriented averaged curvature and Jensen gives
 −<E_spin> ≤sqrt12 F2 sqrt(D_col) + f* N/8 + M/2,
in place of prior generic sqrt(8/3)F2 H4. The same exact N≤(24+6ε)W+M/2 and E² bound unchanged (no claim defect improvement to norm). Thus refined inequality
 c_W W ≤sqrt3 F2 d_col H4+c_M M
          +c0[(A_e sqrtM+B_e sqrtW)^2+(A_o sqrtM+B_o sqrtW)^2]+26||Dψ||².
All constants verbatim prior note:
 a0=3ε/2, m=18ε+8a0+6ε²/8, c0=(1−m/2−sqrt(1−m))/m²;
 A_e=sqrt(8/3)+f*(sqrt(.75)+sqrt1.5)+sqrt(6ε²/64),
 B_e=f*sqrt(36+9ε)+a0 sqrt8,
 A_o=sqrt6+f*(sqrt3+sqrt6), B_o=f*sqrt(144+36ε),
 c_W=1−a0/2−f*(24+6ε)/16≈.962396, c_M=5/16+f*/32≈.313021.
Actual lattice Sobolev (nonnegative multilinear interpolation) W/H4≥w0=(4/25)2πsqrt(2/3)=.8208318913; no sharp continuum lattice equality.

At F2≤7.5, M/H4≤.3061871039, evaluate RHS except leading and residual at W/H4=w0:
 c_W w0−c_M Mbar−c0[(A_e sqrtMbar+B_e sqrtw0)^2+(A_o sqrtMbar+B_o sqrtw0)^2]
 =.067780350975... . Deficit increases with W≥w0 because derivative of RHS error ≤.09478967433 versus c_W=.962396; monotone in F2,M. Leading for d_col≤.002 bounded .02598076212, residual if 26||Dψ||²/H4≤.03 leaves positive .01179958886 contradiction. Thus exact:
  compact chiral ψ nonzero, d_col≤.002, 26||Dψ||²/H4≤.03
      ⇒ actual relevant F2>7.5.
By fundamental log/chord S_W≥(1−O(f*²))F2²/8>7.02 actual local action. Running β_N=(3/π²+o(1))log(1/a), strong threshold reserve arbitrarily close full action (original Startup, support m=o(x/S²) and weak action o(1)), choosing θ=.97 yields b≈.97·3·7.5²/(8π²)=2.0731264 before tiny chord/overhead loss. Thus can take b=2.03 fixed for original marked events in such local support. This is genuine b>2, unlike generic rank-unrestricted .0095 floor. Requires local compact ψ and actual support size compatible with energy mark. No lower rarity probability claimed.

## 2. Direct shell-specific payment of b>2 rare cluster class (no moderate sublevel)
Let rare cluster M, A diagonal principal blocks, W cross exp tail as accepted super-a bypass. Original p0 fixed. In remaining physical shell q/2<|D|≤q⊂(r_*,aδ], use regulator H_q=H+q²I only as positive operator, C_q; |K|²≤5 C_q on shell, ||E C_q^-1/2||≤sqrt2 q. Same actual rosters, high/stable gaps monotone, polynomial lift l1, M_q comparison:
 M+q²I≤M_q≤M+q²L†L, ||M_q^-1(A+q²I)||≤poly x whenever ||W||≪q² (true q≥r_* with prior super-a r_*).
Thus actual rare vector contribution for raw f bounded by
 ||E C_q^-1/2 B_rare,q f||²≤poly x q² a⁴ Σ_C tr(A_C+q²I)^-2.
For any cluster class whose original marked ordinary inverse trace obeys E0[Σ_C anchored i, class tr A_C^-1]≤poly x a^b, use scalar same-block q² (A_C+q²I)^-2≤A_C^-1. Hence this class's share of the square bound (not independent vector decomposition) ≤poly x a⁴ V a^b=poly x a^b. All cross terms already paid by operator comparison. First-inverse variation shell for physical normalized v=a^-3/2 f uses exact factor q and positive Cauchy, giving class contribution ≤poly x a^-3 q a^b=poly x a^{b−2} (q/a), and cross terms with other controlled source shares bounded by geometric mean (vanish too if other shares≤C a²). Sum dyadic shells ≤poly x a^{b−2} δ→0 for b>2. Physical lower band below r_* already arbitrary a^J by accepted first-inverse discard. Thus no coarea or weighted inverse-square estimate needed for any genuinely b>2 marked rare class. This is exact original physical first-inverse accounting, not a claim full rare covariance globally if other classes remain. Regular G/Cobs_q sources separate.

## 3. Localized guard inclusion and precise limitations
If actual principal near-null v=L_C w can be cut into a compact polynomial-small support ψ with d_col≤.002 and residual ratio above, then high local action event supplies b>2. For actual gauge field, cutoff error is controlled by D exponential locality, as in prior action floor. Need deterministic support size m=o(x/S²) to use strong local action rate. A rank-one v spread over polynomial-diameter but very large cluster cannot be marked by total enclosing action automatically; weak action typical may then be large. 

Useful IMS criterion avoiding single patch selection: take smooth scalar η_i partition of unity squares at radius R, support size o(x/S²) (e.g. R=x^.24), bounded overlap. ψ_i=η_i v. If ALL relevant patches have F2_i≤7.5, refined inequality summed over i forces
 .0677 Σ_i H4_i ≤sqrt3·7.5 Σ_i sqrt(D_col(ψ_i)) +26 Σ_i||Dψ_i||².
Here Σ_i residual≤||Dv||²+C/R²||v||², scalar cutoffs D_col scale η_i^4. Therefore if RHS smaller than .0677 H4 sum, some relevant patch has actual b>2 action floor. For v pointwise real rank1 color D_col=0 exactly. With n finite nonzero patches, Σ sqrt(D_i)≤sqrt(n) sqrt(D_col(v)); thus sufficiently small global defect relative to H4 sum suffices (e.g. sqrt(D_col(v))≤.001/√n ×Σ H4_i). Tail cutoffs can make n polynomial; exponential lift. If no dense patch in w support radius R, local Q_C(η_i v)=η_i w and H4_i≥||η_i w||²/sqrt(qmax) from local rare coordinate count, giving Σ H4_i≥1/sqrt(qmax) for normalized w. Then residual sum low enough if (λ+C/R²||v||²) sqrt(qmax) sufficiently small. One can choose earlier microscopic stable IMS radius R0 much smaller than R to reduce ||L||; bound ||L_high||≤C h and ||L_stable||≤C R0/sqrt(m2) by energy Cauchy ||G^.5 H B†||≤1, so ||v||²≤poly h R0². Actual all-cluster guard/size choices and dense exceptional overlap still need proof; no unconditional inclusion. This is a valid explicit conditional localization criterion.

Direct shared p/q color rank defect at same point means both real rank1 there; rank defect can also arise from disjoint support or q supported only on rank1 region of p. Hence d_col(v) small is a genuine subcase, not equivalent to vanishing projected tangent. Projection onto D H1 may swallow derivative even when p has rank≥2/3. This high-action result pays near rank-one localized guard, but moderate projected rank for remaining lower-action configurations and actual regular observation contribution still unresolved. No grade.

