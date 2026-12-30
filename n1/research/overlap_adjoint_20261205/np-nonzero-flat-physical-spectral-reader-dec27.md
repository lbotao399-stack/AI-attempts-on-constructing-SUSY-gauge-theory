# Strictly nonzero flat spectral diagnostic in the physical O and literal q_top lines

Signed /root/np_coefficient_rg, Dec27 UTC. Research only. Distinct from an intrinsic beyond-all-orders remainder of original single-profile R or a proof of instantons. Uses actual accepted (e=0) low physical representation (Generation blob665ec8161370442f24ec4a74efc49f2925192fb7 statement and §6 extends forward cone, Spin(4), Wightman except uniqueness to all weight≤4 fields; Cone d62c681…; fixed original selected jointly good low-state family), earlier fixed-profile all-scale H/H∞, absolute literal g_top calibration, exact operational R. A mixed state version requires the same positive-energy/tempered low Wightman representation (e.g. direct integral of admitted e=0 sectors); do not infer it for arbitrary other averaged functionals. No mass gap assumption. No new regulator or source normalization.

## 1. Positive physical spectral fraction at fixed macroscopic time

Write A=O_ref (fixed highest spin2 component with its physical adjoint) or Q=q_top (literal real pseudoscalar with proper OS phase). The mean-subtracted A has a positive tempered joint translation spectral measure μ_A for its two-point function, supported (p=(E,\mathbf p)) in the established forward cone E≥|p|≥0. This is standard positive-type spectral representation of an actual Wightman field, not a measure inferred merely from finite Euclidean RP hierarchy; invoke precisely Generation physical (e=0) Wightman extension and cone here. For fixed component, conjugate spin reflection phases are included so μ_A positive. Cone + tempered growth implies ∫e^{-TE} E^{k} dμ_A<∞ for any fixed T>0,k≥0; E controls all momenta. Any possible zero-momentum vacuum/center component is harmless for m≥1 below.

Use the SAME explicit fixed thin positive-time profile h=∂_4^m b_δ of accepted fixed-profile NLO, with b_δ nonnegative compact smooth bump support strict positive time, B:=∫b_δ>0, m≥1 fixed (chosen high to suppress low external P). h_r(x)=r^-4 h(x/r); v_A(r)=A(h_r)Ω. Nonzero G_A(r)=r^8||v_A||² for all sufficiently small covered r. Physical positive-time translation by T sends v_A(r) to e^{-TH}v_A(r) in OS Hilbert space. Define the normalization-independent long-time fraction
```
 f_A(T,r) = ⟨v_A(r),e^{-TH}v_A(r)⟩ / ||v_A(r)||² .
```
H≥0, e^{-TH} strictly positive/injective, so f_A>0 for every nonzero state. With no E=0 part of v_A (temporal derivative profile), f_A<1. This is a direct separated reflected correlation of same field with fixed positive time displacement, not a calculated artificial finite source factor.

Laplace–Fourier transform of test: ~tilde h_r(E,p)=(rE)^m ~tilde b_δ(rE,rp), ~tilde b_δ(v)=∫ b_δ(y)e^{-v_0 y_0+i v_sp·y}dy, by exact m integrations by parts. On forward E≥0 and positive-time support, |~tilde b_δ|≤B; pointwise limit B at r→0. Hence
```
 ⟨v_A,e^{-TH}v_A⟩ = ∫e^{-TE} |h̃_r(E,p)|² dμ_A
                    = B² r^{2m} M_A(T) + o(r^{2m}),
 M_A(T)=∫ E^{2m} e^{-TE} dμ_A >0.
```
This is dominated convergence using fixed physical T; no exchange with lattice cutoff, no assumed smooth point operator at coincident time. Strict positive M_A because v_A≠0 and h with m≥1 kills E=0 exactly (and cone excludes E=0,p≠0), hence μ_A has nonzero E>0 weight. M_A finite and positive for every T>0. It is a true physical spectral moment, not estimated by weak coupling or a numerical mass.

## 2. Explicit flat powers in the actual normalized fields

The accepted results give G_Q(r)=G_{q,*} g_phys^4(r)[1+o(1)], H_top(r)=G_O G_Q→H∞>0, so G_O(r)=[H∞/G_{q,*}]g_phys^{-4}(r)[1+o(1)]. Here g_phys²(r)=4/[b log(1/r)], b=3/π² (fixed reference length understood), g⁴=(g²)². Therefore
```
 f_Q(T,r) = [B² M_Q(T)/G_{q,*}] r^{8+2m}/g_phys⁴(r) [1+o(1)],
 f_O(T,r) = [B² M_O(T)G_{q,*}/H∞] r^{8+2m} g_phys⁴(r) [1+o(1)].
```
Both strictly positive and smaller than every power of g_phys. Their product satisfies the exact nonzero flat asymptotic
```
 f_O(T,r) f_Q(T,r) = [B⁴ M_O(T)M_Q(T)/H∞] r^{16+4m}[1+o(1)].
```
Equivalently for dimensionless r in the fixed reference units this factor is exp[−4(16+4m)/(b g_phys²(r))]. Positive coefficient determined by finite physical T spectral moments; no numerical value or instanton interpretation. Exponents are from spacetime dimension and derivative profile, not instanton action. This is an actual nonzero beyond-power **spectral observable**, not an asserted nonzero remainder after subtracting a perturbative Borel sum of R.

## 3. Exact flat contrast to an explicit IR-filtered comparator of original R

Keep literal source and physical O fixed. Define G_A^IR=r^8⟨v_A,e^{-TH}v_A⟩, G_A^rest=r^8⟨v_A,(1−e^{-TH})v_A⟩; both positive, exact G_A=G_A^IR+G_A^rest. Define R_rest=C/[G_O^rest G_Q^rest] using same exact numerator C=|κ_ref|² G_{O,*}G_{q,*}. This is a prescribed spectral filter at fixed physical T, not a claim to equal canonical perturbation theory. Then exact actual operational ratio R=C/(G_O G_Q) obeys
```
 R/R_rest=(1−f_O)(1−f_Q)<1,
 R/R_rest−1 = −[B² M_Q(T)/G_{q,*}] r^{8+2m}/g_phys⁴(r)[1+o(1)] .
```
Strict nonzero flat IR contribution relative to this explicitly defined filter decomposition (f_O subleading by g_phys^8). Both R and R_rest share every formal power asymptotic coefficient wherever such asymptotic series exists. The split is not unique; no all-order/flat component of R singled out independent of filter. Alternatively actual two-center smeared O state v_O+e^{-TH}v_O, same literal topological Q and same UV reference norm, gives exact R_two/R_single=[1+2f_O(T)+f_O(2T)]^-1<1, negative nonzero flat contrast. This changes the physical profile by fixed macroscopic displaced copy; not intrinsic correction in original single-center profile. These positive fractions exist even in free theories, so by themselves not evidence of a specifically nonperturbative dynamical mechanism.

## 4. Interaction-sensitive nonzero flat contrast against exact free shape

For the **literal Q scalar** we can additionally prove an exact distinction from the free spectral shape, not just positivity present in free theory. Fixed proper Spin(4) covariance makes its centered separated Euclidean kernel radial (pseudoscalar reflection sign incorporated in positive temporal spectral kernel). Define C_Q(T)=∫e^{-TE}dμ_Q at T>0. M_Q(T)=∂_T^{2m} C_Q(T) by dominated exponential integral. For canonical free q_* of dim4, positive point temporal kernel C_*(T)=c_* T^-8 with c_*>0, so M_*(T)=c_*(8)_{2m} T^{−8−2m}. Suppose M_Q(T) proportional to M_*(T) for all T>0. Integrate 2m times: C_Q(T)=c C_*(T)+polynomial of degree≤2m−1. C_Q bounded for T≥T0 by positivity and exponential damping (indeed tends μ_Q(E=0)); polynomial must be constant. Radial covariance then gives actual separated Q kernel c times canonical free radial kernel plus constant, for all nonzero separations. Smearing original h and reflection kills constant (m≥1); G_Q(r)=c G_{q,*} exactly on separated profiles. This contradicts independently proved absolute literal running G_Q(r)/G_{q,*}~g_phys^4(r)→0 and nonzero Gram (c=0 would give zero). Thus there exist fixed T1,T2>0 with M_Q(T1)/M_Q(T2)≠(T2/T1)^{8+2m}. This uses actual physical running and spectral/Lorentz covariance, not an assumed mass gap or arbitrary free-field amplitude.

Let f_*(T,r) be exact canonical free long-time fraction of q_*(h_r) (positive for all r), and define
```
 D_Q(r;T1,T2)=f_Q(T1,r)−[f_*(T1,r)/f_*(T2,r)] f_Q(T2,r).
```
For exact free shape with any multiplicative normalization this contrast is identically zero at all r. For actual Q at the asserted fixed pair, f_*(T1,r)/f_*(T2,r)→(T2/T1)^{8+2m} by same dominated moment argument. Hence
```
 D_Q(r;T1,T2) = [B²/G_{q,*}] [M_Q(T1)−(T2/T1)^{8+2m} M_Q(T2)]
                 · r^{8+2m}/g_phys⁴(r) [1+o(1)]
```
with strictly nonzero signed constant. This is an **interaction-sensitive flat spectral contrast** in the same literal topological field (not mere free IR fraction), existential fixed macroscopic time pair, no numerical identification or sign asserted. It detects actual spectral shape unlike a normalization scheme tautology. It does not compare to a fully summed interacting perturbative expansion at fixed physical T; indeed fixed macroscopic T probes IR physics while g(r)→0. No conclusion of an intrinsic beyond-all-orders correction to original one-center R or instanton sector. Together with exact flat state-dependence/no θ nonzero-index theorem this separates actual nonzero auxiliary spectral diagnostic from unproved unique flat dynamical coefficient.

Signed. No repository writes/grade. Independent audit requested.

The existential T pair can be chosen from positive rationals in any prescribed nonempty open interval: M_Q(T) is real analytic on T>0 (Laplace transform, exponential spectral bound), so if M_Q(T)/M_*(T) were locally constant on one open interval it would be globally constant, already contradicted. Pick two rational times with unequal positive ratios by continuity. This is still not a numerical identification of which pair, but gives a countable operational search without new state/profile selection. For each fixed such pair, the h_r spectral contrast is the stated nonzero flat asymptotic.

### Sharp bounded-energy variant

Replace e^{-TH} by the joint energy spectral projector Π_{0<H≤E0}, with one finite physical E0 chosen sufficiently large that both positive μ_A have nonzero E^{2m}-weighted measure in (0,E0] (exists because each v_A nonzero and m≥1). The same dominated limit on bounded E has M_A(E0)=∫_{0<E≤E0} E^{2m} dμ_A>0, and all flat asymptotics apply. Thus exact R split versus exclusion of this explicit finite-energy part is a strict nonzero flat correction with a bounded-energy interpretation, no mass gap or nonzero light-cone assumption. If desired choose E0 also such that high-energy component nonzero for both sufficiently high q; their divergent UV norms while bounded-energy contribution O(r^{2m}) guarantee it. Again this is a fixed spectral comparator, not identification with canonical all-order perturbative sum.