# Independent review: R119 original Wilson electric Bernstein calculus

**Verdict:** accept analytic formulas (1)–(7), exact original one-link heat subordination, positive Lévy representation, and the coupled real Casimir identity on the stated polynomial core. The §4 mean/variance estimates are controlled, not an approximate heat substitution. No physical inverse norm or genuine D06 closure follows. Read actual source electric convolution in physical temporal plaquette `546c14a22e50a603767f9c394d32606853f2811e` and R115 local massive-ball `trace_dtn_kernel115.md`; they have the same normalized eigenvalues and outward radius derivative. This independent review checks the analytic scalar extensions, not a new transfer construction.

## 1. Independent radial-domain derivation; actual original spectral measure

One-link SU(2) spherical harmonic of degree l=2j corresponds to λ=l(l+2)=4j(j+1), `k=2I_{sqrt(1+λ)}(b)/b`. The real radial energy is the massive four-ball mode energy without the common angular surface factor. The following explicit change of variables avoids ambiguities of the radial trace at zero and completely verifies the closed form used in (1). Let x=log(b/r) and χ(x)=r²ζ(r)=r w(r), where ζ=r⁻¹w. Then the ζ Hilbert norm with measure r³dr equals ∫|χ|² dx. The unperturbed w energy transforms exactly to
```
q₀(w) = ∫₀^∞ [ |χ'+χ|² + b²e^(−2x) |χ|² ] dx.
```
At x=0, w(b)=0 gives χ(0)=0. For any finite derivative-energy w with this outer trace, h=χ'+χ belongs to L²(dx). Local absolute continuity gives χ(x)=∫₀^x e^{−(x−s)} h(s)ds. Young's inequality shows χ∈L², then χ'=h−χ∈L². Thus χ belongs to H¹₀ of the half-line. The cross term 2Re∫barχ χ' vanishes (the boundary traces of an H¹∩L² half-line function vanish at infinity and at zero). Conversely every such H¹₀ χ defines a finite-energy zero-outer-trace w. Hence in this common coordinate the auxiliary form is exactly that of
```
B_b = −d²/dx² + 1 + b²e^(−2x)  (Dirichlet at x=0),
dom(a_b)=H¹₀(0,∞).
```
It is densely defined, closed, selfadjoint as a form operator, and ≥1 + b²e^(−2x). In original coordinates this is (B_b≥I+r²). In particular Hardy's inequality for the original w and all required density claims follow directly, no origin boundary condition imposed by hand.

The actual Bessel solution uλ,b has prescribed u(b)=1, behaves as r^(sqrt(1+λ)−1) at zero, and its companion K branch cannot have finite energy. Integrating the energy against the Bessel ODE gives the outer term b³u'(b): lower origin term scales to zero, including at λ=0. To prove variational minimality without presupposing smooth competitors at zero, the equation is valid against compactly supported variations on (0,b), which are dense by the half-line representation above. The potential pairing is continuous by Hardy. Thus qλ cross terms with zero-trace variations vanish; positive quadratic remainder proves unique minimizer. For the λ0 baseline, r⁻¹u is in the ζ Hilbert space because u is regular at zero.

Minimize by adding arbitrary ζ of zero-boundary form domain. By spectral positivity (B_b≥1), for λ≥0 the unique minimizer is (-λ(B_b+λ)^{-1}v_b), in the operator domain. Expanding the completed square gives (λ||v_b||²−λ²⟨v_b,(B_b+λ)^{-1}v_b⟩), exactly (∫ λt/(t+λ)dμ_b). The support (t≥1) is rigorous, but **not** (t≳b²): the actual radial potential decays deep in the half-line. The identity computes the true original radius derivative shift (b³(b_λ−b_0)) for any λ≥0.

## 2. Real-order asymptotic, measurability and positivity

In the real-order integral for Iν(b), substitute y=b(1−t). The integrand after factoring (e^b b^{-1/2}) and constants is (e^{-y} y^{ν−1/2}(2−y/b)^{ν−1/2}1_{0≤y≤2b}). For each ν≥1, it is dominated by a constant times (e^{-y} y^{ν−1/2}). The limit gives Iν(b)~e^b/√(2π b) with ν-independent leading coefficient. Positive spectral derivative from (1) and the limiting ratio 1 prove (2), including convergence of the improper integral. No uniform limit over unbounded λ is needed.

Under the log-coordinate unitary above, (B_b) is a continuous bounded potential perturbation of one fixed half-line Dirichlet operator. Thus its resolvent varies continuously in norm for b>0. The transformed vector v_b is (r u_{0,b}(r)) at (r=b e^{-x}). For b in any compact subinterval of (0,∞), maximum principle (or positivity of the increasing Bessel ratio I₁(r)/r) yields (0<u_{0,b}≤1); hence dominated convergence in L²(dx) gives norm continuity. For s>0, (t²e^{-ts}) is continuous vanishing at infinity on [1,∞), with local norm continuity in s. By continuous functional calculus and norm-resolvent continuity this makes ((b,s)↦⟨v_b,B_b²e^{-sB_b}v_b⟩) jointly continuous there. This explicitly justifies the required positive integration; no measurable-selection of an eigenbasis is needed. The author's unit-interval rescaling also gives the same result.

The scalar Laplace-difference formula (∫_0^∞(1-e^{-λs})t²e^{-ts}ds=λt/(λ+t)) holds for t≥1. Tonelli therefore yields (3) exactly. At λ=1, positivity and ((1-e^{-s})≍min(s,1)) prove Lévy integrability. The finite positive truncated compound Poisson laws have Laplace transforms (e^{-f_{β,ε}(λ)}) converging to (e^{-f_β(λ)}). Their tails are uniformly bounded by ([1-e^{-f_β(1/A)}]/(1-e^{-1})), since (f_{β,ε}≤f_β). Dominated convergence in (3) as 1/A→0 gives tightness; Laplace transform uniqueness proves the probability law without assuming an original physical positive path measure. For each j, spectral decomposition of the central convolution identifies the original normalized character ratio with the heat integral in (4). This is equality of bounded operators by density of polynomial functions; the Bochner/strong integral of heat operators is a positive contraction. The heat parameter is auxiliary, not an RG-time random variable of the physical field.

Optional stronger consequence of the same support t≥1: for 0<c<1,
```
∫(e^{cs}−1) Λβ(ds)
  = ∫_β^∞ b⁻³ ∫ c t/(t−c) μ_b(dt) db
 ≤ 2c/(1−c) fβ(1).
```
Indeed compare the integrands to the λ=1 fraction using ((t+1)/(t-c)≤2/(1-c)). In particular Lβ has a finite exponential moment at each c<1 (uniform bound for the truncated laws, then Fatou/portmanteau). This is not a physical-tail estimate at angular scale β and not an inverse-heat bound.

## 3. Actual coupled Casimir, no projection or inverse positivity

On full L² of the link times an independent unitary auxiliary representation, the matrix multiplier U is unitary pointwise. For right translation g→g exp(tT_a), the product rule and group multiplication give D_a(Uf)=U(D_a+S_a)f, exactly in that order. Both D_a and S_a are skew-adjoint on their natural algebraic domain and commute with one another. The coupled Casimir equals U⁻¹ R U, with Rρ preserving every finite original j block. Ordinary SU(2) decomposition on that block gives total spin J in the tensor products of j with auxiliary spin constituents, satisfying |J−j|≤d; the unaffected left-index multiplicity does not change this spectrum. R is scalar on an original block; both spectral projectors therefore commute, not just their formal differential expressions.

Multiplication by a matrix coefficient of finite ρ preserves the algebraic polynomial core, though not a single fixed spin j. The normalized convolution K and its inverse both act there diagonally, native spin eigenvalues strictly positive. On this core (U⁻¹ K U=k(4Rρ,β)) with the same normalization. Taking the inverse there is legitimate and (K^{-1} U K=U k(4Rρ,β)^{-1}k(4R,β)=Uexp[fβ(4Rρ)-fβ(4R)]). In the final expression joint functional calculus is unambiguous. No bounded inverse or positive measure representing it is claimed. Auxiliary color matrices commute with the original Fock pointwise J precisely because these are disjoint tensor factors; no claim that their derivatives commute with J. External coefficient contractions remain separate. The stated first-order Duhamel formula is the standard derivative of (e^{-(4s-t)Rρ}e^{-tR}) and is exact on the polynomial core (sign as written). No uniform global conjugation bound is inferred.

## 4. Independent audit of actual mean and variance

For ν=1, I₁(r)/r is positive, comparable to (e^r(1+r)^{-3/2}) from the asymptotic and the r→0 series. Consequently for r≥b/2,
(u_{0,b}(r)≤C e^{-(b-r)}), and globally (u_{0,b}(r)≤C b^{3/2}e^{-(b-r)}) for b≥1. The integral (∫_0^{b/2} r u^2 dr=O(b^5e^{-b})) is negligible. On r≥b/2 put z=b−r. The normalized integrand (b^{-1}r u^2 1_{0≤z≤b/2}) is bounded by (C e^{-2z}) and converges pointwise to (e^{-2z}), using the Bessel ratio asymptotic for fixed z. Thus (‖v_b‖²/b→1/2). Inverse order follows from the positive selfadjoint lower form bound (B_b≥I+r²): the variational characterization of each inverse quadratic form on its own form domain gives (⟨v,B_b^{-1}v⟩≤⟨v,(I+r²)^{-1}v⟩). On r≥b/2 the integrand of the latter is ≤(2C e^{-2(b-r)}/b); on the complement the preceding exponentially small bound suffices. Hence (⟨v,B_b^{-1}v⟩=O(b^{-1})).

No unjustified differentiation of an improper signed quantity is needed. In the exact nonnegative Lévy integral use Tonelli and elementary gamma integrals:
```
∫ s Λβ(ds)   = ∫_β^∞ b⁻³ ||v_b||² db = (1/2+o(1))/β ,
∫ s² Λβ(ds)  = 2∫_β^∞ b⁻³ <v_b,B_b⁻¹v_b> db = O(β⁻³).
```
The first asymptotic follows directly from (∫_β^∞ b^{-2}db=1/β) and the proved b→∞ limit. These finite moments justify fβ'(0), −fβ''(0) by dominated differentiation on λ≥0. If L denotes the probability law, its Laplace transform is H=e^{-f}; ((1-H(λ))/λ→E[S]) by monotone convergence. For the second moment (∫ S²e^{-λS}dL = H''(λ)) for λ>0, and as λ↓0 monotone convergence plus analytic right-limit formulas give (E[S²]=f'(0)²−f''(0)). Thus variance is exactly −f''(0), and (β S→1/2) in L². The candidate's spectral log-Lipschitz statement follows from concavity; in particular on the coupled (j,J) label one gets
```
|log(k(4j(j+1))/k(4J(J+1)))|
  ≤ 4 fβ'(0) d(2j+d+1).
```
No unjustified extrapolation to an interacting thermal J-weighted physical norm or use of polynomial weak concentration at exponential accuracy. The remaining tasks explicitly noted by the author are real.

## 5. Independent exact controls and limits

`python3 -I -B r119_research/verify_electric_bernstein_review119.py` runs exact algebra checks: 6 Hardy completed-square radial polynomial cases; 27 positive spectral mixture divided differences and exponential moment fraction inequalities; 26 direct quaternion-polynomial SU(2) right-vector/Casimir projection and inverse-ratio controls. For the last group use the actual spin-1 adjoint rotation matrix U(q), nontrivial original harmonic functions of degrees 1,…,4, concrete real right vector fields, projectors on each possible coupled spin by Casimir polynomial interpolation, and strictly positive rational diagonal values for the ratio. This verifies derivative orientations and finite algebra, not identities of transcendental Bessel values or an analytic radial PDE. No Codex. The author's separate Lean finite algebra certificate does not formalize the radial continuum, probability representation or native electric transfer; analytic proof above is independently reviewed as such.

## 6. Independent audit of §5: quantitatively rare slow radial rates

**Accept (8),(9) and high-rate exponential moment.** This does not change the earlier restriction on inverse or physical J-weighted estimates.

The heat row integral is a well-defined bounded nonnegative function by positivity, exhaustion and the sub-Markov property of the half-line Dirichlet semigroup with nonnegative potential (1+r²). On the finite interval r∈[b/20,b], the operator in x=log r is smooth with uniformly elliptic principal part; it admits the ordinary parabolic comparison. For compactly supported inputs 0≤f≤1, the comparison with w+v uses the following boundary data: w(0,r)=1 at initial time, v(t,r0)=1 on the artificial lower boundary, and 0≤w+v on the actual outer Dirichlet boundary. The solution is nonnegative, ≤1, and satisfies no new boundary condition at r0. Monotone passage to input 1 therefore proves the asserted row bound. In computing the residual use (D_x=r∂_r), (a'=r_0(1-a²)), and (D_x²e^{-ar}=(a²r²-ar)e^{-ar}); both residuals are exactly nonnegative for r≥r0. At tb=40/b, a(tb)=tanh 2>19/20 since the sum (Σ_{k=0}^{5}4^k/k!>39) proves (e^4>39). The resulting row bound (2e^{-19(r-r0)/20}) is valid whether or not it is less than 1. No path-boundary derivative has been taken.

For the spectral estimate, write the actual positive symmetric kernel of (e^{-t_bB_b}) as p. Pointwise Cauchy–Schwarz and (S_b≤1) yield the author's inequality (‖e^{-t_bB_b}v_b‖²≤∫|v_b|² S_b). In fact a slightly sharpened independent bound follows directly by kernel symmetry and (2|uv|≤|u|²+|v|²):
```
<v_b,e^{-t_bB_b}v_b> ≤ ∫ |v_b(x)|² S_b(t_b,x) dx.
```
The candidate's global Bessel bound changes measure as ( |v_b|²dx=r u_{0,b}²dr≤ C b³ r(1+r)^{-3}e^{-2(b-r)}dr) for b≥1. The exponent (2(b-r)+.95(r-r0)) has negative r derivative, hence minimum at r=b, equal to (.95·.95b=.9025b). For r<r0, (2(b-r)≥1.9b). Both use an integrable radial weight (∫_0^∞r(1+r)^{-3}dr=1/2). Spectral extraction from the author's squared norm yields (2t_bL_b=.04b), thus exponent .8625. The sharpened quadratic form would use (t_bL_b=.02b), giving .8825 instead. The advertised weaker estimate (8) is fully rigorous, including (L_b<1) where the retained low set is empty.

Integrating the positive Lévy density (∫_0^∞ t²e^{-ts}ds=t); the low rate at each b is bounded by (b²/2000). Thus (9) follows with (C(1+β)^2e^{-.86β}) (or .88 by the sharpened bound); no hidden dependence on a spin cutoff. Both exponents at β=4logN give physical powers above 3. Associated low law is finite compound Poisson; by independence of high law and this low law the probability the combined variable differs from the high variable is ≤ (1-e^{-Λ_lo}). This is the usual probability total variation convention sup over events. Uniform scalar ratio follows by (0≤1-e^{-λs}≤1) for every λ, regardless of j. The difference of normalization-free kernels is relative only on the raw spectral blocks: this does not authorize a norm-small conjugation after a noncommuting physical multiplication.

On the high part (t>T_β=β²/2000), for any 0<z<Tβ, integrating the moment-generating increment gives (zt/(t-z)≤z/(1-z/Tβ)). Its integral is finite because (∫ b^{-3}||v_b||²db=f'_β(0)). To get equality of the limiting probability exponential moment, not merely a Fatou inequality, choose any z′ strictly between z and Tβ. The Poisson approximants have uniformly bounded exponential moment at z′ by the same estimate, so their moments at z are uniformly integrable; weak convergence then passes them to the limit and monotone convergence passes the positive Lévy integrals. For (z=T_β/2), Markov gives the written upper tail. Since (2z f'_β(0)=(1+o(1))β/4000), choosing A sufficiently large compared with the fixed desired K makes the probability at A/β ≤ exp(−Kβ) at large β. Only the **high** law has this improved scale; the genuine original law can retain its low-rate rare component.

The independent exact script now also verifies the two symbolic supersolution residual identities, exact positive exponential-series lower bound for tanh, both numerical rates (.8625 and .8825), and 176 rational sign/envelope/high-rate moment controls. Analytic maximum principle and semigroup kernel existence are independently checked here rather than formalized in this script.

## 7. §6 replacement is legitimate on original retained midpoint approximants

**Accept with stated finite-band and source-scope restrictions.** Directly reread R118 `twocut118.md` §§2–3 and independent `twocut_review118.md` §B: their input is any bounded finite-spin-band operator of a specified bandwidth, not a polynomial multiplier assumption except for convenient generation of that bandwidth and norm. The original physical X and joint spin MGF remain exactly the same.

On the finite polynomial core, K_hi=K D⁻¹, with D central and bounded invertible on the touched raw support of a. Hence (K_hi⁻¹ a K_hi = K⁻¹ D a D⁻¹ K). No factors of D from outside the support survive. The midpoint error is exactly ((k^{-1}δa k)(k b k^{-1})), δa=a−DaD⁻¹; in particular the order of D and D⁻¹ may **not** be reversed. On m touched links (‖D‖≤1), (‖D⁻¹‖≤e^{mε}), (‖D-I‖≤1-e^{-mε}). Expanding (DaD^{-1}-a=(D-I)aD^{-1}+a(D^{-1}-I)) gives norm ≤ (2(e^{mε}-1)‖a‖), thus (C mε‖a‖) for retained m=O(β) and large β. Spin diagonal D cannot create a new spin-offset block of a. It and its inverse act only on the same stored-link support; old endpoint and parity structures are unchanged because D is central gauge-invariant and spin/Fock-even.

Apply the original mixed half-electric bound to δa and b, with exactly the original spin degrees. The R118 retained shape domain provides m≤l+C₀≤(20/9)β+C₀, strict exponential length surplus and uniform per-anchor shell count, so mε is harmless even with other fixed polynomial costs. The adjoint error is the reversed mixed word with signs of powers reversed, supported at the same anchors. This supplies the actual original midpoint norm, not an approximate-state norm. The same argument bounds a sum of path terms provided it is the **same retained shape domain**, with absolute coefficient weights as in R118; it says nothing about convergence of the untruncated rational inverse. For an unbounded derivative insertion one would need the separate R118 normal-ordering and spin moment argument; the present statement is the bounded finite-band coefficient setting.

Therefore the squared error has the stated (O(polyβ N^{-7.04})) price per anchor (or weaker exponent 6.88 from the original (9)); its transverse Parseval estimate uses original physical state, not a changed thermal denominator. Even if the elementary covariance-to-symbol transfer costs N clock values, the available power remains >3. This is an error estimate at the midpoint only, not a proof of a new literal source insertion or of the remaining site-conjugate commutator row. The independent finite two-link algebra check, including exact adjoint and detection of the incorrect D⁻¹aD orientation, supports this distinction.
