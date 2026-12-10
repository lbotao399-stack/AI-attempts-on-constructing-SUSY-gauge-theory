# R121: plaquette-local resultant angular release of the original ordered Wilson log jet

Issue #300 / PR #303 D06, original Wilson–Majorana only, human operator Renko6626, native Dot root, no Codex. Input 07dd3c7a5f78a164b0e4d498e0819affc06e94b1; main 30547abd7e244914dc7db866fa854e93794b83bb; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Original strict inner negative subpole, all AP, even admitted tori, β=4 log N, actual signed denominator. Inputs R119 partial_gauss119, shift_dtn119, long_dtn119 (and independent reviews); R120 angular_levy120, walk120+walk_review120, heat120+heat_review120. This supplies a new **actual fixed ordered term** site/midpoint estimate, with no global total-order or connected-component cap β/27 when every actual shifted plaquette has a controlled count. It is not a summed middle-order bound, a literal source/contact theorem, separated commutator estimate, or D06 closure.

## 1. Geometry of active shifts and product-angular law

Use the genuine original log angular measure v_beta(g) dg from R120. Let I_beta=∫theta² v_beta(g)dg=(3+o(1))/β, theta fundamental eigenangle, u=2 sin(theta/2) on SU(2). The auxiliary probability is normalized theta² v_beta dg / I_beta. Consider a deterministic ordered label of n≤C₀β log commutators of the whole contracted polynomial a on actual stored links, n_e marks on link e, active roster E={e:n_e>0}. Assume m=|E|=o(β), in particular the R119 adaptive sparse retained foreign roster if all active labels lie there. All statements about sparsity are hypotheses here, not an assertion that every retained tuple is already sparse in its relevant shifted leg.

Join two active links if they touch the same actual spatial Wilson plaquette. Let B run over connected components, with m_B links, n_B=Σ_{e∈B} n_e. This partition depends only on marked link labels, not angle variables or physical fields. For each ordered auxiliary group product on link e, Q_e (left or consistently right product), let u_e=|Q_e−1| in quaternion chord; set s_B=Σ_{e∈B} u_e. Assume

    n_B ≤ β/27   for EVERY component B.                            (A)

There is no global n≤β/27 condition: different components can each carry a growing number of occurrences, subject to n≤C₀β. In particular this restriction is on corrected connected components, not the full path support. Interpolants replace a jump of angle theta by t theta with t∈[-1,1], independently between variables and independent of their angular direction, allowed to depend on theta. The R120 independently reviewed projection MGF is eventually, uniformly in all these laws and unit directions, log MGF ≤(11/10)q², |q|≤q₀=.95, and at q₀ log MGF ≤2/3. For scalar coefficients in [0,1] use convexity and centering. R120's exact noncommuting quaternion martingale decomposition thus gives the single-component tail
```
P(s_B≥r) ≤ K^{m_B} exp[−a q β r + (11/10)n_B q² + C q n_B/β], 0≤q≤.95,
```
and at q₀ with the quadratic term replaced by 2n_B/3. Here a=199/200 and K is a fixed finite net cardinal on S³; the drift is uniformly bounded under (A). This is a law of independent **auxiliary angle variables** only. In particular groups Q_e on different links are independent in this integration, not physical gauge variables.

Let d=.43, c'=2(1.01)^3 and c''=c'+1/500. The R120 sharp guard can be made uniformly strict in the following useful sense. Put B₀=(11/10)/27, r*=2 B₀ q₀/a. For 0≤r≤r*, q=ar/(2B₀) gives cost a²r²/(4B₀). For r*≤r≤d use q₀ with rate arq₀−2/(3·27). Since a²/(4B₀)>c'', and the latter rate minus c''r² is a concave quadratic positive at both endpoints, for the entire interval [0,d] we obtain

    P(s_B≥r) ≤ C K^{m_B} e^{-c''βr²}.                               (1)

All guardrails are exact rationals; rate at d is h*=a q₀ d−2/81=.381766141975…>3/8, larger than c''d². Consequently the **capped near moment has no factor β per component**. From tail integration applied to s_B∧d,

    E [1_{s_B≤d} exp(c'β s_B²)]
     ≤ 1+C K^{m_B} ∫₀^d 2c'βr e^{−(c''−c')βr²}dr
     ≤ (1+C c'/(c''−c')) K^{m_B}.

Define the joint near region by every s_B≤d, and the complementary far region. Independence between components gives

    E [1_near exp(c'β Σ_B s_B²)] ≤ exp(C m),
    P(far) ≤ C Σ_B K^{m_B} exp(−h*β) ≤ C m K^m exp(−h*β).           (2)

In particular the overhead is exp(O(m)), not exp(O(m log β)); on m=oβ it is subexponential. Neither statement prices the cumulative sum of individual step lengths. These estimates apply in arbitrary high n≤C₀β assignments obeying (A), including n>β/27. If m=0 use the identity shift, no far error.

### 1a. Stronger local-plaquette release, even for connected corrected rosters

The component condition (A) can in fact be replaced by the strictly weaker condition

    n_p=Σ_{e∈p∩E} n_e ≤ β/27 for EVERY spatial plaquette p touching E.        (A')

Keep the same m=oβ and global n≤C₀β. Let P_E be the incident spatial faces, so |P_E|≤4m, and let s_p=Σ_{e∈p∩E} u_e. Use the **local** near event s_p≤d for all p∈P_E. Every face has at most four active edges, and the single-subset R120 proof above applies with n_p and at most K^4 instead of K^{m_B}. Thus uniformly for a face,

    E[1_{s_p≤d} exp(c'β s_p²)] ≤ C,    P(s_p>d) ≤ C exp(−h*β).

Although the face events and face weights overlap, the **auxiliary** random rotations Q_e on distinct edges are independent. Set g=(1/2)(1.01)^3=c'/4. Define f_p=1_{s_p≤d} exp(gβ s_p²). For product probability on the independent Q_e, generalized Hölder yields

    E∏_{p∈P_E} f_p ≤ ∏_{p∈P_E} (E f_p^4)^(1/4) ≤ C^{|P_E|/4} ≤ C^m.       (2')

For completeness, integrate any one edge variable. At most four factors depend on it by the actual four-face incidence. Apply ordinary Hölder with exponent four to those factors, padding by constant one if fewer than four. Replace each incident factor by its conditional fourth-root fourth moment as a function of the remaining variables. Repeat over all variables; the fourth powers cancel the previous roots, and Tonelli yields exactly the indicated full fourth moments. This proves (2') without an assumption of independent faces. The complement obeys

    P(some s_p>d) ≤ C |P_E| exp(−h*β) ≤ C m exp(−h*β).                     (2'')

The bound removes the K^m prefactor even in the bare far probability. No independence of the *physical* links or their densities was used. A connected chain of many parallel shifted links with adjacent links in a common plaquette, each n_e≤β/60 and at least three such links, can obey (A') while violating (A), because each face sees at most two of them. Thus this is not just a reformulation of the component result.

In the rest of the proof use either the component event (2) and (A), or preferably the local face event (2'), (2'') and (A'). For (A') the real base exponent is gβ Σ_p s_p² instead of c'β Σ_B s_B², paid by (2').

## 2. Actual multi-component site norm, including complex derivative circles

Use true C=vFκ=JJ*, X=k C k, T=J* K J, k²=K, as in R119. For any deterministic product of **real** shifts on E, arbitrary total displacement angle R=Σ_e θ_e, equation (4) of partial_gauss119 gives both scalar ratio signs (forward particularly cheap, inverse bounded by H) with H=β∑_p(∑_{e∈p} θ_e)^2. This uses original physical T expectation, auxiliary trace ratio only as a bound, original AP seam Haar, and full-space translated functions. It does not replace the original transfer by the partial projection. Recall that R119 shift_dtn119 §2 extends the ratio to the actual complex shifts at a real marked slice with imaginary parameters y_e small, using the two-adjacent original electric kernels and a held real W. The original negative-mass bound allows absolute comparison whenever R=o(β) since the scalar W is bounded by exp(CβR). The nonmagnetic J_F ratio costs exp(C R+C Σ|y_e|) by the original uniformly gapped Gaussian factor. Thus the actual R119 estimate applies without requiring R≤.43:

    ||J^-1 R_g J||_{T,2} or ||J* R_g J^{-*}||_{T,2}
     ≤ C exp[C Σ(θ_e+|y_e|)+(β/2)Σ_p Θ_p²+
                Cβ Σ y_e² + Cβ m/N].                              (3)

Here g is the product of complex left shifts on the indicated E with real polar parts of angles θ_e, positive polar parts y_e; allow the genuine reversed orientation. The derivation of (3) is precisely the R119 real Haar then weighted imaginary trace, not complex change of integration contour. Positive absolute comparison involves only those active link ratios and the real mark; no intermediate Gauss insertion. These constants may depend on the fixed compact κ strip, complex tube, C₀, not on paths or lattice volume.

For a base real shift in the near region (2), every active plaquette contains active edges from at most one component B. In that block ∑_{p}Θ_p²≤4(Σ_{e∈B} θ_e)^2 by the actual four incident spatial faces at each stored edge. Since s_B≤d implies θ_e≤1.01 u_e, the β part of (3) is at most 2(1.01)²β Σ_B s_B². Total angle is O(m)=oβ, so PR53 negative mass comparison is legitimate uniformly on the entire near region at each fixed large cutoff (pointwise sup exp(O(βm))=exp(oβ²)). This is the source of the block improvement; replacing all components by one total sum would unnecessarily impose a global angle cap. More generally under (A') and the face near event every active edge has u_e≤d (each belongs to a face). Thus total angle is still O(m)=oβ, and the exact incidence expression bounds (β/2)Σ_p Θ_p²≤(β/2)(1.01)² Σ_p s_p² directly, retaining the individual faces.

Insert ordered complex angles with total Cauchy radii r_e at each active link. Move the *fixed real* factors to their resultant base shift by conjugating complex factors by unitary rotations; this preserves axis norm and the sum of radii. At each e the real polar displacement differs by ≤C r_e and imaginary y_e≤C r_e as in R119, for fixed small sup r_e. On each face apply Young with 1/100 to the real base term and its perturbation. Summing four-face incidence gives

    (β/2)Σ_p Θ_p² ≤ c'β Σ_B s_B² + Cβ Σ_e r_e²,  c'=2(1.01)^3.

Under (A') the same facewise Young inequality instead gives (β/2)Σ_p Θ_p²≤gβ Σ_p s_p²+CβΣ r_e². The two ratio signs, nonmagnetic factors, terminal pressure and absolute comparison then give complex-circle bounds with the whole real-base weight exp[c'βΣ_B s_B²] or exp[gβΣ_p s_p²], respectively, times exp[Cβ Σr_e² + CΣ r_e + C m]. Here Σr_e=O(√(m n/β))=O(√m)=oβ for the choice below. Real constants may absorb the uniform O(β m/N). Any additional complex Fock/link coefficient factor is handled on the same small uniform tube as R120; only derivatives along active stored links are inserted.

## 3. Pair first, then cut the paired ordered integrand

For an ordered label n_e on the R118 retained finite word P=k(K^-1 aK)b k^-1, use F=-log(K/k₀), ad^n F(a) in heat120 §2, actual finite PW core. The contracted color word a has d_{a,e} adjoint visits on edge e, D_e=d_{a,e}+d_{b,e} total, fixed CAR endpoints included by its original degree conventions. First expand via the actual finite lower jump cutoff, then remove using the integrable paired identities. At each mark (I−T_h)c is -theta times an integral s∈[0,1] of T_{exp(s theta L)} D_L c. This places one guaranteed derivative on a. Before imposing ANY cutoff on final products, independently invert every angular variable: average its odd prefactor over ±theta. The exact signed box formula
```
 [G(theta)−G(−theta)]/2 = theta ∫_{−1}^1 G'(t theta) dt/2
```
iterated in each variable supplies the second product of theta, one additional derivative of the whole ordered expression per mark. Fixed ordering is retained: the resulting translations on link e in the rightmost factor are the products of exp(t_i theta_i L_i) in their actual order; the coefficient includes intermediate translations at s_i t_i theta_i and all actual derivative factors. Every t_i and s_i is integrated against its independent uniform interval measure. So **the angular law of the final real product before taking the remaining derivative at its base is exactly the law of §1**, with normalized theta² jump weights and radial t_i interpolation. This conclusion is unchanged for reversed products and Haar-normal-ordered adjoint; chord of inverse equals chord of product. This identifies what was only auxiliary in walk120.

Now and only now partition the *already differentiated integrand* into the two measurable domains (2) or (2'),(2''), using the **real base resultant shift** Q_e, not a variable cutoff inside the derivative. No derivative of an indicator is introduced, no commutation of intermediate rotations is assumed. This is an exact additive decomposition of the integrated ordered jet. If needed restore gauge-equivariance by the standard full tuple compact average, never a projection in the intermediate charge. The radial law and resultant chord event are conjugation-invariant under the appropriate gauge action on each edge, so the partition is covariant as a linear integral. It is not a partition of literal physical source marks.

For site near, the same Bernstein/circle argument as heat120 bounds the guaranteed first derivatives by ∏(C d_{a,e})^{n_e} on real multiaxis contracted word, zero at degenerate edge d_a=0. After complex rotation, the rest of the coefficient costs exp(C Σ D_e r_e) and fixed Fock row factors. Use total r_e=ξ n_e/(1+D_e+√(β n_e)) as in R120, share equally over its n_e variables. ξ small so all complex continuation tubes valid. The Cauchy bound for the one extra derivative per angular variable is ∏[(1+D_e+√(β n_e))/ξ]^{n_e}. Since βΣr_e²+ΣD_e r_e≤C n, and Σr_e≤C√(m n/β), the remaining constants cost C^n e^{C m}; the same true J orientation for the adjoint follows by normal ordering actual real translations and reflected analytic parameters as in R120, not by commuting J with K. Applying the explicitly integrated near real weight (2) or (2') by the Hilbert norm triangle to *the actual paired operator integrals* proves, for either thermal site orientation, before 1/n!,

    ||J^-1 E_near J||_{T,2}+||J* E_near* J^{-*}||_{T,2}
      ≤ C e^{C m} I_beta^n
         ∏_{n_e>0} [C d_{a,e}(1+D_e+√(β n_e))]^{n_e}.              (4)

A sign orientation may only improve the magnetic factor; we used both. All original raw coefficient prefactors s^ell and bounded anchor factors are suppressed on both sides. In contrast with heat120's .91 weighted angular moment, the factor I_beta here is the true unweighted angular second moment (3+o1)/β; derivative constants C are still not numerical. The only overhead from many components is e^{Cm} (including Fock relative bounds), not β per component.

For the far piece at the physical midpoint k E_far k^-1, the second mixed derivatives in this already paired integrand are normal ordered at their real interpolated arguments (exact product rule and rotation of axes by real unitary adjoints). The scalar indicator just selects points in integrals, so it does not enter the derivative product. As in heat120/R119 long_dtn119 §2, use derivative spin powers on a single side of the multiplier of total band D_e and the original X interval Abel + joint spin fourth moments; fixed real rotations commute k and preserve raw spin. Hence for each fixed choice of auxiliary parameters and their base derivatives the midpoint norm and actual adjoint are bounded by
```
 C exp(.48 S+o(ell)+O(1))
      ∏_{n_e>0} [C d_{a,e}(1+D_e+√(β n_e))]^{n_e},
 S=.27 ell+3.9 M≤.60β.
```
The bound is uniform over the original angular directions, interpolants and every real resultant (no real magnetic tilt at X here); any extra derivative can act on the bounded coordinate factors or wavefunction, with at most fixed multiplicative choices per mark. Thus Hilbert-valued triangle *linearly* integrates the selected probability in (2), or the sharper (2''), not its square root. This proves for both actual original-X midpoint placements
```
 ||k E_far k^-1||_{X,2}+||(k E_far k^-1)*||_{X,2}
  ≤ C m K^m exp(−h*β+.48 S+o(ell)+O(1)) I_beta^n
        ∏_{n_e>0} [C d_{a,e}(1+D_e+√(β n_e))]^{n_e}.              (5)
```
With the local-plaquette condition (A') the prefactor m K^m in (5) is replaced by C m by (2''), with the same derivative price. All integrals are finite after pairing on the actual finite-volume domain, first with finite spin and positive lower radial cutoff and then by the displayed uniform angular/thermal domination, as in R120. The exact ordered coefficient is the sum of these two pieces.

## 4. Scope

Equations (4),(5) are **actual paired ordered jet estimates**, not scalar probability proxies. They release arbitrary distributed corrected links on the sparse roster, including connected rosters under (A'), potentially total n=O(β), from the single-global-angle/order cap and retain a physically sized bare far *linear* angular factor (h*>3/8). The stronger actual face result uses no decoupling of the physical measure, only generalized Hölder on auxiliary independent link angles. However the product derivative price must still be summed over n and over marks with 1/n!, and a strict real length shell must pay every factor exp(Cm) and the .48S midpoint spend. For a high-high shape ℓ≥cβ, m=oβ makes e^{Cm} subexponential in length, but not the unknown C^n when n=Θβ. In particular no guarantee for a face with n_p>β/27 (the large connected component itself is no longer an obstruction under (A')); and even on the distributed class, no certified uniform site price on the full intermediate jet or actual far physical residual after unbounded derivative summation. The high-high cap δ≥1/32 is not proved. No summable distant site commutator or contact theorem for this approximation; actual literal signed source, mass soft and Ward/D10 remain unpaid. This advances a concrete actual site/midpoint ingredient on one class; it does not imply a new hard complete V exponent.

Finite Lean/exact Python checks below certify the rational tail guards, graph incidence inequalities and paired algebra only; the actual analytic transfer/complex comparison and integration arguments are not fully mechanized.

Author actual native replay: Lean 4.36/mathlib lake env lean -t0 -DwarningAsError=true Blocks121.lean exit 0, twelve finite declarations only standard propext/Classical.choice/Quot.sound or fewer, no sorryAx. python3 -I -B verify_blocks121.py exit 0: 431 exact optimized rational guards, 396 actual finite cubic incidence/Young/paired noncommutative box checks, 32 exact overlapping-face generalized Hölder fixtures. Fixed finite fixtures certify algebra, not physical site norm. Independent analytical review requested.
