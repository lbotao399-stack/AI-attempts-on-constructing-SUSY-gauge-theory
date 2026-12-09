# R101: joint two-mass scaling on the enlarged window and a compensated inverse-sixth gap moment

D06 Issue #300, PR #303, original Wilson–Majorana, operator Renko6626. Native Dot Astra derivation, independent of the two-endpoint estimate's authors. Input PR head `000b267d447abd30d1d1c3cb7bfd131cb1ba465d`; conditional on its R101 successor's **two-endpoint comparison** (frozen candidate blob `22de90c822556fdbbd10a4d1c455b3014ed6496c`, (R101-a,b)). Separate review of that input is required. This note establishes its consequences; the last section is a new observable, not a claim of D06 completion.

Keep the strict negative subpole mass, original compatible all-AP calendar, β comparable to log N and physical ruler a (fixed P=Na or the stated joint exhaustion, a exponentially small in β). Use the genuine centered additive mass, original signed jets for Euclidean Hessians, and the positive original transfer for spectral statements. Set e=β^(-1/2), b=β^(-11/20), g0=b^(1/3)=β^(-11/60). All bounds are uniform on the specified strip. In §§1–2, g tends to zero and g/g0 tends to infinity. No previously derived estimate on the independently β-rescaled scalar polar trace is enlarged here.

## 1. The complete Euclidean distribution, joint true translation sectors, and packets

The R101 source error relative to the finite-volume, same-mass free crossing is bounded by C(e D^(-9/2)+b D^(-3)+b²)+sp, D=1+shortest four-distance. For Euclidean Hessians this holds at distinct sites, even on the same slice: R99 signed-jet identity, `39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d`, is independent of placement of the thermal cut. It is not an equal-time product of two relative transfer insertions. The midpoint bound for reversed transitions is O(b²+N^(-6))+sp. Define M=e g^(-3/2)+b g^(-3); M tends to zero (the first term equals β^(-9/40)(g0/g)^(3/2)).

**Rotation.** For a fixed smooth compact ψ with all jets through total degree 3 vanishing at zero, R100 `774738bde64d909f435a546d4d08681ccf4f1e3a`, reviewed at `63755aa28d69903ace69685c8becf8f918da2a33`, extends to

    g^(-2) Σ_h H_N(h) ψ(gh) = [3/(2π⁴)] ∫ |x|^(-6) ψ(x) dx
          + Oψ(g + e g^(-3/2) + b g^(-3) + b² g^(-6)) + o(1).

Indeed for 0≤p<8, using |ψ(gh)|≤Cψ(gD)^4 on a ball of radius Cψ/g, the cost of a D^(-p) error including g^(-2) is bounded by C g² Σ_{1≤d≤Cψ/g} (1+d)^(7-p) ≤ Cψ g^(p-6). Apply p=9/2,3,0. The free O(D^(-7)) kernel correction costs O(g); the collision site costs zero. The mass and AP Fourier-cell replacement on this compact window costs O(β^(-1)+(1+Cψ/g)/N) per block, which is O(b); crossed with the free D^(-3) block and squared, this fits the last two terms. The radial leading free distribution and O(g) quadrature error are unchanged by enlarging the window, since 1/g is still poly(β) and N is exponentially large. Zero spherical average annihilates the integral. One must not subtract a diagonal transfer product in this statement.

**True global momentum-sector aggregate.** In R100 `f7a028bb5d77e36a05c471c9fcf75a4f61c7d899`, reviewed at `50826fea426e6fe580bdde3220cede8e68fe6829`, μ_N⁺ is the positive joint forward measure of the complete single-site source for the original transfer, in the actual neutral Hilbert space, with h=log(λ_i/λ_j)≥0, k=k_j−k_i on the scalar translation grid and weight p_i |A_ji|². Its scaled measure g^(-6) μ_N⁺ under (h,k)→(s=h/g,K=k/g), on 0≤s≤B fixed, has the same finite weak limit (including total mass)

    [3/(16π²)] (s²−|K|²) 1_{|K|≤s} ds d³K/(2π)³.

To check the hypothesis that changes, at t=floor or ceil(u/g), u>0 fixed, D≥1+t for all toroidal spatial displacements. The scaled finite crossing error is ≤C_u(M+M²)+sp. The omitted reverse term costs b²/g⁶+N^(-6)/g⁶+sp, uniformly in all k-phases. The infinite massless free block replacement for |gz|≤L fixed is O(β^(-1)+(1+t+L/g)/N)=O(b), and the same product estimate applies. R100 then applies without a changed Fourier, momentum-grid or energy-cut argument: use global domination |L_N(t,z)|≤L_N(t,0), compact-window convergence at moving z for the periodized smooth momentum tests, recover tightness by matching the total, identify all mixed polynomial moments under the e^(-s) tilt, and remove the tilt on s≤B. Thus μ_N⁺{h≤Bg, |k|≥h}=o(g⁶) and μ_N⁺{h≤g}∼g⁶/(480π⁴). No individual Fourier mode nor support restriction for eigenstates is asserted.

**Packets.** For f=L^(-3/2)e^(igK·y)1_cube, L=ceil(R/g), choose R→∞ so slowly that R³ M→0; e.g. R=M^(-1/6), polynomial in β. The ℓ¹ squared norm is L³. Relative to g³, the distinct-clock error after summing all actual site pairs is O_u(R³(M+M²)); the retained physical midpoint costs O(R³(b²+N^(-6))/g⁶)+sp. The AP block error O(β^(-1)+(1+t+L)/N)=O(b) fits this budget also. The actual counting-ℓ² unit packet limit g^(-3) μ_f⁺{h≤vg}=(v−k)_+²(v+2k)/(16π²)+o(1), k=|K|, v>0 fixed, follows from the unchanged free Fejér and tilted reconstruction argument in `e8efe8f67691ecf02b312509097ddf03a8eb9405`, review `398458fa2188b42ac148ee84ab4b06586c57b4fd`. It is not a single full-volume momentum eigenmode.

## 2. A logarithmic spectral observable with the actual physical infrared regulator

Let W be any fixed bounded continuous function on R³ acting on the *velocity ratio* V=k/h (centered lattice representative for k). For h=0 assign any bounded value; the filtered weight below is zero there. Define the isotropic probability measure

    dΠ(v) = [15/(8π)](1−|v|²)1_{|v|≤1} d³v.

Choose ℓ=β^(-11/60)(log β)², U=1/log β, τ=ceil(1/ℓ). Then ℓ≪U→0, a/ℓ→0, and log(U/ℓ)/log β→11/60. Define on the **entire true forward measure**, not a one-body proxy,

    J_N(W)=∫ (h+a)^(-6) (1−e^(-τ h))⁶ W(k/h) dμ_N⁺(h,k).

Then

    J_N(W)/log β → [11/(4800 π⁴)] ∫ W(v) dΠ(v).                         (A)

This is an actual physically IR-regulated, mesoscopically compensated spectral observable of the full site mass. For W=1 the filter is the sixth finite difference of the forward transfer clock: if L_N(t)=∫e^(-th)dμ_N⁺, then J_N(1)=(1/5!)∫₀^∞t⁵ e^(-at) Σ_{j=0}⁶ (−1)^j binom(6,j) L_N(t+jτ) dt. This is the positive forward spectral transform, not the periodically wrapped two-point function at real time or beyond its thermal period. The physical regulator a is genuine but the compensator removes sensitivity to gaps of order a. For W≥0 positivity gives, for the *uncompensated* physical inverse moment as well,

    liminf (log β)^(-1) ∫ (h+a)^(-6) W(k/h) dμ_N⁺ ≥ [11/(4800π⁴)] ∫ W dΠ,  (B)

with nonnegative values at ties. There is no matching physical upper bound in (B).

**Proof.** Put F_N(x)=μ_N⁺{h≤x}. The total mass is uniformly bounded (R90 bounded complete site insertion; R100 contact `7971f3653004e595169240354d26f1ab34ecf507`), whereas F_N(g)/g⁶→1/(480π⁴) along every sequence g→0 with g/g0→∞. Hence F_N(x)≤C x⁶ uniformly for ℓ≤x≤2 (otherwise a violating subsequence must have x→0, contradicting that limit). In particular F_N(ℓ)≤Cℓ⁶. The full integral below ℓ has absolute value ≤‖W‖∞ τ⁶ F_N(ℓ)=O_W(1), because (1−e^(-τ h))/(h+a)≤τ. No assertion about F_N(a)/a⁶ is used here. Above h=1 the cost is O_W(1) by bounded total mass. For U≤h≤1 use dyadic shells and F_N(2x)≤C(2x)⁶; the total is O_W(1+log(1/U))=o(log β).

At scales x∈[ℓ,U] the shell cost from replacing (h+a)^(-6)(1−e^(-τh))⁶ by h^(-6) on x≤h<2x is O_W(a/x+e^(-τx)). Indeed 0≤1−(1+a/h)^(-6)(1−e^(-τh))⁶≤6a/h+6e^(-τh). The geometric shell sum at x=2^jℓ is O_W(1), since τℓ≥1. The bounded-weight half shell at the final U is O_W(1) as well.

At scale x∈[ℓ,U], the rescaled integral over x≤h<2x against h^(-6)W(k/h) converges **uniformly in x** to (log 2)/(80π⁴) ∫W dΠ. Indeed every sequence of such x tends to zero and x/g0→∞; apply §1 to the bounded function 1_{1≤s<2} s^(-6) W(K/s) on 0≤s≤2, assigning zero at s=0. Its only potential discontinuities lie on the two zero-limit-mass energy boundaries. Under K=s v, the limiting joint density factorizes into (s⁵/(80π⁴)) ds dΠ(v). Sequential compactness is not needed for the uniformity: a failure of the supremum bound on this moving interval would itself furnish a violating sequence. Summing floor(log₂(U/ℓ)) shells with this o(1) uniform error, and dividing by log β, proves (A). The proof also permits indicator velocity tests whose discontinuity surface has Π-mass zero, by the same weak-convergence argument. In particular the complete compensated weight with |k|≥h is o(log β), and a signed W(v)−W(Rv) for a spatial rotation R gives o(log β). The positive integral in (B) dominates its filtered counterpart pointwise. Example: Π(|v|²)=3/7 (for bounded-test use its truncation min(|v|²,1)); constant 11/(4800π⁴) is the known contribution of the resolved scales, not an infrared critical exponent of the Wilson theory.

**Limits.** Absolute pointwise R101-b paired with a general physical angular test costs Oψ(e a^(-3/2)+b a^(-3)+b² a^(-6)) before using further structure; signed angular probes of the unknown q covariance can therefore not be declared controlled at g=a. Formula (A) pays all unresolved low-gap mass by its explicit vanishing time filter, not by proving a cone or isotropy for the physical h=Θ(a) weight. (B) does not assert that a sixth-power physical susceptibility is saturated by mesoscopic states. Neither statement pays the unfiltered physical angular H3 term, arbitrary graded D06 or a tuned trajectory, adds an obstruction, or warrants credit. No Codex or external referee claim.
