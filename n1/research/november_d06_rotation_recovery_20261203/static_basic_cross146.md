# R146 root: the actual static vertical Schur cost is relatively small on a growing genuine basic band

Original Wilson–Majorana D06 **Issue #300 / evidence PR #303**, human owner Renko6626; native Dot root author, distinct native Astra math/source review. Input 5629b37c6833701d09f9aa69b63a32b11fba22be; main 9190bc865d835b542d7673c72288c693a22b77cb; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Original smooth compact positive μ_c, strict real homogeneous subpole mass, all AP, β=4 log N, V=N⁴, A=β+R²(1+logβ)², R=Cβ²(1+logβ). No new physical regulator, source, signed denominator, score, tuned limit or claim of physical gap. Actual pins: low_horizontal144.md 3390c390214f11404eaee6e39cdd95004bf2d95b §§1–3; weighted_vertical_band144.md c7207a85f39d795c2b28670874f046c64ea46e1c §§1–3; cartan_horizontal145.md 7e16a535d0773e3d22df6c7a49f3956f0e7a979f; cartan_geometry_ref145.md e1ab199444432e688e12d0b2b64cd1102c2380e2; gauge_neutral_jets145.md 6dd861d5d6ed5cc500a8f1f56d991f064df88a90; original clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 and shell138.md 6bf754a651082b9ff57b44d850b4f1259549b767. The R146 vertical-gap/Schur companion proves the all-domain vertical gap and exact variational elimination separately.

## 1. True growing basic spectral band cannot concentrate its differential on bad fields

Work first on full unanchored M=SU(2)^(4V), weighted compact Hodge form h1=||d·||²+||δ_μ·||², true positive Hα=h1+A||B·||², Q=B*L^-1B, L=BB*, P=1−Q a.e. Put d_U=sqrt λ_min(L). Let H_b be selfadjoint generator of h1 restricted to invariant basic H¹ 1-forms (gauge pullback invariant AND horizontal), on their closed L² subspace. R145 proved density, closedness and compact embedding at fixed N. Consider the actual full basic spectral band Π_b(Λ)=1_[0,Λ](H_b), **0≤Λ≤A**. No gauge-sector-gap assertion for this growing Λ. No smoothness of basic eigenforms beyond the actual H¹ form and H_b operator domain is needed.

Use the exact R144 scalar pin and box cutoff, not a substitute scalar law. The two plaquette based holonomies transform by simultaneous adjoints at their base. Their two-loop stacked displacement T, and thus each soft pin s_j=κ(σ_min(T)/δ), δ=c/√β, is gauge invariant. Fixed box averages f_b and their softmin F=−L0^-1 log Σ_b exp(−L0 f_b), L0∼log N∼β, are gauge invariant; a fixed partition need not be lattice-translation invariant. Choose ℓ as a rounded sufficiently large constant multiple of (β²+Λ/β)^(1/4), m≈ℓ⁴, constant c0 as weighted_vertical_band144.md. For 0≤Λ≤A this ℓ is polylogarithmic and ≪N. Constants in the all-H¹ pin inequality are uniform in this range by low_horizontal144.md §§1–2. For c0≤r<r+Δ≤2c0, χ=χ(F) equals one on D_r={F≤r}, zero above r+Δ, |χ'|≤C/Δ. Formula (1) of weighted_vertical_band144.md holds for **any full H¹** y, hence b here:
  S=∫χ²|b|² ≤ C δ²/m ∫χ²|∇b|² + C (L0²+Δ^-2)/m² ∫_{D_(r+Δ)}|b|² .
The same local Weitzenböck bound as R134 holds, now without penalty. Crucially χ²b lies in the *full* basic form domain since scalar χ is gauge invariant and multiplies horizontal forms. If b lies in a true character, do not restrict the domain when testing χ²b; use the full basic generator first (it commutes with translations), and restrict the conclusion afterwards. The exact form equation h_b(b,χ²b)=<H_b b,χ²b> and product rule give
  ∫χ²|∇b|² ≤ Cβ S+2|<χb,χH_b b>| + C Δ^-2/(mδ²)∫_{D_(r+Δ)}|b|².
This is a form identity with the actual metric connection and Hess logρ, not a boundary PDE on a singular quotient. The bounded Lipschitz cutoff is admissible by the weak H¹ product rule.

Set E_b(r)=sup_{b∈Π_b(Λ),||b||=1}∫_{D_r}|b|², zero if the band is empty. Both b AND H_b b belong to that actual band and ||H_b b||≤Λ||b||. Hence the displayed middle term ≤Λ E_b(r+Δ)||b||². Absorb Cβδ²/m times S for large β, obtaining exactly the R144 recurrence with Λ in place of λ*:
  E_b(r) ≤ C[Λ/(βm)+(L0²+Δ^-2)/m²] E_b(r+Δ).
Take J=floor(c1 m), Δ=c0/(2J), with c1 small after the fixed recurrence constants; choose the multiplicative constant in ℓ sufficiently large before c1. Then Λ/(βm) is sufficiently small uniformly, (L0/m)²=o(1), Δ^-2/m²≤C c1². The rung factor is at most 1/2 for large N. Iterate from 3c0/2 to 2c0 to give E_b(3c0/2)≤2^-J=exp(−c m), superpolynomial in N since m≥cβ². The construction depends on the chosen band cap Λ, not on b. Then use the same Caccioppoli with r=c0, Δ=c0/2; right side ≤polyβ E_b(3c0/2)||b||². Thus
  ||1_(D_c0) ∇b|| + ||1_(D_c0) db|| ≤ sp ||b|| .                  (1)
Exterior antisymmetrization costs only fixed degree. The deterministic R144 floor d_U²≥c/(β+ℓ²) outside D_c0 implies (1) on D={d_U²<c/(β+ℓ²)}. Here and below sp means C_p N^-p for every fixed p, uniformly over the whole band and stated masses. No pointwise L∞ estimate of H_b heat, no inverse moments for arbitrary basic-field sections, no H_b eigenfunction smoothness at rank drop, and no extrapolation to all high fields or arbitrary spectral caps asserted.

## 2. Actual horizontal-horizontal vertical curvature and a relative bound for the shorted form

Let v be ANY gauge-invariant vertical H¹ form, v=Qv. Genuine R146 all-H¹ bound (R144 low_horizontal144, (6)) with ℓ≈(A/β)^(1/6) gives h_v(v)=hα(v)≥Γ||v||², Γ≥cβ³(1+logβ)^(8/3), see the distinct companion proof. Define H_v from restricted closed dense invariant vertical form. Density at fixed N by smooth invariant approximants then Q; global inverse moment R144 for bounded smooth sections permits Q into H¹. For b basic, db=Λ²P db in distribution (Cartan for invariant horizontal fields). For v vertical invariant, δv=0 by Haar-average scalar test. Hence hα(b,v)=<db,(dv)_HH>.

On the open full-rank set, write v=B* z, z=L^-1 Bv and |z|≤d_U^-1 |v|. Since B fieldwise smooth and full rank there, z∈H¹_loc when v∈H¹. X_j are the actual gauge vector fields, v=Σ z_j X_j^♭, so by the weak product rule
  (dv)_HH = (Λ²P) Σ z_j d(X_j^♭).
All derivatives of z appear wedged with a vertical X_j^♭ and vanish in the wholly-horizontal projection. Freeze z when differentiating the X_j^♭ factors. For the real periodic Wilson lattice in the left frame, X_z,e=Ad_(U_e^-1) z_x−z_{x+e_j}; variation only of one link slot and its connection, with bounded adjoint matrices, gives |Σ z_j d X_j^♭|²≤C Σ_e (|z_x|²+|z_(x+e_j)|²)≤C|z|² by fixed incidence (R145 independent actual Maurer–Cartan proof). There is no volume factor or derivative of z in this bound. Therefore pointwise |(dv)_HH|≤C d_U^-2 |Bv| on the actual full rank set, which has full μ_c measure (also ≤C d_U^-1 |v|). This identity need not imply any inverse moment weighted by v outside the band. On D={d_U²<c/(β+ℓ²)}, use instead simply |(dv)_HH|≤|dv|, not pointwise inverse.

For b∈Π_b(Λ), split the actual inner product on D and its complement. Equations above and (1) imply
  |hα(b,v)| ≤ C(β+ℓ²) ||db|| ||Bv||+sp||b|| ||dv||
             ≤ [C (β+ℓ²)/√A sqrt(h_b(b))+sp||b||] sqrt(h_v(v)).    (2)
This is a genuine static virtual curvature estimate for EVERY vertical form test (including possible concentration on singular fields), exploiting the *source band* in the basic input, not assuming weighted inverse tails on v. The Riesz map T on D(h_b) is defined by hα(b,v)=<T b,H_v^1/2 v>, with fixed sesquilinear convention; H_v^1/2 maps D(h_v) onto L²_vert since Γ>0. From (2),
  ||T b||² ≤ ε_Λ h_b(b)+sp||b||²,      ε_Λ=C(β²+Λ/β)/A, Λ≤A.       (3)
The estimate is homogeneous; at arbitrarily tiny energies it remains relative plus additive sp, not purely relative on every vector.

The exact variational shorted static form on D(h_b) is h_b(b)−||T b||² (not asserted closed globally). Thus on the **true growing basic spectral band**
  (1−ε_Λ) h_b(b)−sp||b||² ≤ inf_{v∈D(h_v)} hα(b+v) ≤ h_b(b).
Here (β+ℓ²)²≤C(β²+Λ/β). Through Λ≤β³ the price is O(β²/A); through the actual full penalty scale Λ=A the price is O(1/β). In particular ε_Λ→0 uniformly in the stated growing caps, so the previously retained static vertical curvature is *relatively small on these actual incoming basic waves*. It is not zero and not known small on arbitrary high basic source derivatives. Exact static optimizing v0=−H_v^-1/2 T b has norm ≤ C sqrt(ε_Λ/Γ) sqrt(h_b(b))+sp||b||, and h_v(v0)=||Tb||². For ζ in fixed resolvent sector |arg ζ|≤π−δ, use scalar spectral calculus for H_v≥Γ:
  ||(1+ζ H_v^-1)^-1||≤Cδ,
  ||(1+ζ H_v^-1)^-1−1||≤Cδ min(1,|ζ|/Γ).
Then the actual vertical dynamic form correction T*[(1+ζH_v^-1)^-1−1]T on ANY two b1,b2 in this true band is bounded by
  Cδ min(1,|ζ|/Γ) [C sqrt(ε_Λ) √h_b(b1)+sp||b1||]
                                  [C sqrt(ε_Λ) √h_b(b2)+sp||b2||].
This improves the relative vertical retardation price on these inputs, not a proof of the fully twisted effective Schur resolvent domain or physical angular scaling. On a true grid restriction all geometry commutes with translations and true H_b band is the intersection with that character; the estimates apply there. No off-grid identity of physical gauge action is used.

Exact invariant gradients satisfy db=0, so T b=0 identically, consistent with R143/145 forced resolvent equality. The genuinely neutral coexact angular currents remain; their basic projection has not yet been shown to lie in this spectral band with the required physical cutoff-weighted energy. The higher static high-basic virtual transitions, every high endpoint correction, contact and original normalization stay in the calculation. No claim of small total H3 angular susceptibility or complete physical E14/D06.

## 3. Same static estimate on the actual projected low Hα spectral waves

For y in the full Hα band λ*≤1 below the charged gap, choose the original ℓ≈√β and D={d_U<c/√β}. R145 gives y invariant and Py basic. R144 nested estimate plus same inner cutoff as above yields ||1_D ∇y||≤sp||y||. R144 weighted deep inverse tail also yields ∫_D d_U^-2 |y|²≤sp||y||² (already proved in R145 from the nested, deep-tail and layer-cake estimates). In full H¹ from R144,
  ∇(Py)=P∇y+(∇P)y,
and the actual connection derivative bound Σ|(∇_e P)y|²≤C(1+d_U^-2)|y|² a.e. Thus ||1_D d(Py)||≤sp||y||. Repeating (2) with b=Py (without pretending Py is H_b spectral) yields
  ||T Py||²≤C β²/A h_b(Py)+sp||y||² ≤ C β²/A hα(y)+sp||y||²,
using the independently audited R145 relative h_b(Py) bound. This is directly the physical corrected low propagating subspace at k=0 in R142/143/145, through the actual basic coordinate map; it is still not a price for replacing any of the original angular vertices at high intermediate energies. All conclusions hold per homogeneous strict mass before any separately centered averaging.

The following finite exact and Lean checks certify only recurrence, gap-to-cross, Schur and degree/scale arithmetic; actual compact elliptic, form and local gauge curvature arguments are analytic, separately source-reviewed. No full continuum mechanization.
