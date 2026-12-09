# A positive finite-box source formula for the retained auxiliary score

**Candidate for distinct review.** Native Dot Astra aux_review105, acting for Renko6626. Original Wilson–Majorana all-AP D06, Issue #300 / PR #303, input `24211da2e0eef09cda672955da507046b680e776`, frozen criterion `496b64b7c802cf87e13431a8b22630ea45a352a2`. No Codex. Inputs: R105 conditional-fiber theorem (frozen candidate `82b32264cc47d859ce4e611adbc03a0ef58abaf1`; independent scope review `fb78346b717f53587ecc8ba9987bf395a8f7abed`), made from R104 native all-link Gaussian completion `400078af848498d58c325ffdfbc52c25269baadd`, exact link rule `6d98007b3cfd44ea112a442cf7e6499e0d8dd741` and PR #53 common-gap/comass `f2f17d338387bba7ef075c905fcffe116fae9151`. Input `b720b50b0f6c8070a8e9ae33d88c4725f7423bf9` fixes the normalized physical band. Compare the R104 finite-path inverse `b6cce2845664b5493c3b97946ff854266d9617ca`, Eq. (E2)–(E3).

**Claim.** On the admissible continuous auxiliary event B of the conditional-fiber theorem, the retained score g_x(A)=E_{π_A}[(1/2)Re tr(D⁻¹)_xx] (additive onsite mass units) can itself be computed to superpolynomial absolute error from the actual auxiliary link staples within O(β² log β) of x, by the *local source derivative of a positive finite partition*. There are no long links or global spectral solve in this formula. Two globally admissible frames agreeing on this neighborhood have scores differing by at most twice the error, regardless of the topology of any interpolation between the frames. For compact H3 and fixed physical band filters the global approximation price is sp at either native K_cal=1 calendar. This is stronger than saying a conditional covariance is short: it makes the previously global conditional **mean** a specified local test in the remaining auxiliary measure. It does not say that two such local tests are weakly correlated under that measure.

## 1. Actual positive box with the correct boundary leakage

Use the native site graph distance d on the torus and permit any harmless fixed enlargement by a nearest-neighbor step. Write b=ceil(β² log β), s=b+10, so the boxes below fit in the torus for late N. Let I be the set of variable bonds whose two endpoints lie in B_x(b); all other nodes are pinned to the central 15-rule choice n=0 at their own staple orientation V_e. Let J=B_x(b+4s+10) consist of **sites**, all 12 spin-color coordinates per site retained; write P for the orthogonal projection onto them. Retain the auxiliary J_e on bonds within distance b+4s+14 of x; here J_e is the four-vector staple, not the set J. At any configuration n on I use the original seam signs, true node matrix Ad(U_e(n_e)), and true Wilson hops. Form the rectangular map
```
S : H_J → H_{J⁺},     S = (D_m + τ P_x) P restricted to domain H_J,
Q_J(τ) = S†S,       J⁺= { sites within one hop of J } .
```
All its entries use only the supplied staples. Keep every hop leaving J, via rows in J⁺. At τ=0 this is exactly the principal compression of Q=D†D for any completion, not the square of a Wilson operator with deleted boundary rows. Set
```
Z_J(τ) = ∑_{n_I} [∏_{e∈I} w_e(n_e)] det Q_J(τ;n_I)^(1/4),
f_x^loc(A) = ∂_τ log Z_J(τ)|_{τ=0}.
```
The factor 1/4 is required: for the original positive oriented vacuum, log Pf(CD)=(1/4)log det(D†D) up to a mass/choice independent constant. Frame priors w_e have no source dependence. This local partition is an *approximating density on box choices*, not the true action of an independent Majorana fermion on an open box and not the marginal law of the auxiliary frames. Conditional Wilson factors already included; no repeated plaquettes.

For A∈B and **every** n_I, extend by the central choices at all other links in the actual frame. This is a positive configuration with singular gap ≥g₀/β, as also holds along any single-edge short geodesic between its nodes. Fix 0<g≤g₀/β proportional to 1/β and M>sup||D||. On these configurations Q≥g² and Q≤M². For v supported in J, ⟨v,Q_Jv⟩=||D v||²≥g²||v||². The same bounds hold along all paths needed below and on the padded-box compression. In particular Z_J(0)>0 and its displayed derivative exists; small real τ also preserves the gap. No assumption that a Dirac matrix truncated to J has a gap. If a globally bounded definition away from B is wanted, use 0 when a local staple is not in the certified interval or when the minimum over the **finite** box assignments of λ_min(Q_J(0)) is below g². Neither test removes an A∈B. This convention gives a measurable cylinder; only the base-mass jet on good data is used.

## 2. Comparing log densities without comparing global determinants

Here is a self-contained finite-path proof. For t∈[g²,M²], let
```
E_(s+1)(t) = T_(s+1)((M²+g²−2t)/(M²−g²)) /
              T_(s+1)((M²+g²)/(M²−g²)),
L_s(t) = (1−E_(s+1)(t))/t .
```
E(0)=1, hence L_s is a polynomial of degree s. On that interval |L_s(t)−1/t|≤ε_s=2g⁻² exp(−2(s+1)g/M): the denominator of the first display is half the sum of powers ±(s+1) of (M+g)/(M−g), and log[(M+g)/(M−g)]≥2g/M. Consequently L_s approximates **both** inverses Q⁻¹ and Q_J⁻¹ in operator norm at ε_s. For K containing the endpoints of e∈I and their at most two-hop neighbors, as well as for such a K at x, all powers up to s of Q have the same K,K block as powers of Q_J, because Q has hopping range two and K is padded by more than 2s sites in distance. Each entry of Q inside J is the original one by construction. Thus
```
||P_K (Q⁻¹ − [Q_J⁻¹]_extended-by-zero) P_K|| ≤ 2 ε_s.
```
No volume loss, boundary convexity, extension of the exterior to a globally gapped interpolation in A, or use of an inverse on the original exceptional set.

For fixed A and the pinned exterior, compare the true unnormalized Pfaffian weight with W_J=det Q_J^(1/4). Vary a single link e∈I along its short SU(2) geodesic, with nonvarying links at arbitrary admissible node choices. Uniformly ||∂D||≤C R, R=Cβ^(-9/2), so ∂Q=(∂D)†D+D†∂D has both indices in a bounded K around that bond and trace norm ≤C R. The same variation of Q_J is its principal restriction. Jacobi's formula and positive orientation show
```
|∂ log Pf(CD) − ∂ log W_J| ≤ (1/4)·2ε_s ||∂Q||₁ ≤ C R ε_s .
```
Now telescope between two full assignments on I, one bond at a time, at most |I|≤C(1+b)⁴ unit-time paths. The oscillation on this box of log[Pf(CD)/W_J] is ≤C |I| R ε_s. No attempt is made to match the enormous additive exterior contribution to either log partition. With common positive product priors on the interior, the true conditional law π_A^pin given all exterior labels 0 and the local box law with W_J differ in TV by at most exp(C|I|Rε_s)−1. This is sp, with constants volume-independent. Pinning is a mathematical comparison at fixed A; no estimate of the probability that the actual exterior equals 0 is made. For the derivative in a fixed n_I use ∂_τD=P_x, so the trace norm of ∂_τQ is O(1) with bounded support and
```
|q_x(n_I,0) − (∂_τ log W_J)(0)| ≤ C ε_s .
```
Supremum of |q_x| on B is Cβ (bounded rank and ||D⁻¹||≤Cβ); the same suffices for the local score up to O(ε_s). Taking expectations costs at most C ε_s+Cβ[exp(C|I|Rε_s)−1].

## 3. Removing the artificially pinned distant choices

Use the actual π_A influence matrix C and the weighted resolvent D_*=(I−C)⁻¹ of the R105 conditional-fiber result. Fix A. Compare the full stationary random-scan updates to the system whose outside-I updates reset the site to label 0 and whose inside-I updates use the same original full conditional kernels. Its stationary law is the true pinned measure on I, with deterministic outside labels. Indeed in finite time each outside site is eventually reset, and the remaining finite-volume chain on I has strictly positive conditionals. A stationary maximal coupling for the two random scans gives p_e≤Σ_f C_ef p_f+1_{e outside I}; therefore
```
p_e ≤ min(1, 2 exp[−λ dist(e,Iᶜ)/β])
```
for some fixed λ>0 (weighted row bound of D_* ≤2). This use of Dobrushin does not posit contraction of the continuous auxiliary frames, or a second physical clock. Telescope q_x using its actual single-choice oscillation C R β² exp(−λ' d(x,e)/β). Since d(x,e)+dist(e,Iᶜ)≥b−O(1), weakening the exponent slightly leaves one summable edge exponential costing Cβ⁴. The absolute difference of the full and pinned first marks is ≤C R β⁶ exp(−c b/β). Combine with §2 to obtain uniformly on B
```
|g_x(A)−f_x^loc(A)| ≤ C R β⁶ exp(−c b/β)
                     + C ε_s + Cβ[exp(C(1+b)⁴Rε_s)−1]
                   ≤ C exp(−c' β log β).
```
If two admissible frames agree on the specified staple vectors (both strengths and orientations) within the ball and use the same fixed rule for labeling shell directions, the local partition and its score coincide, thus the difference of g_x is bounded by twice this error. This also avoids comparing along a frame-to-frame path which might cross a Pfaffian zero. The result concerns only the disk of input staples. The augmented plaquette auxiliaries used to make these staples are likewise within one further fixed stencil. No uniform agreement is claimed for frames merely *close* on that disk.

## 4. Physical price and remaining obstruction

Under the restricted positive marginal, ||g||∞≤Cβ, ||f^loc||∞≤Cβ+sp on B. For per-mass centering, replacing either or both entries in any two-point covariance costs ≤Cβ exp(−c'β logβ) uniformly per pair (by expanding the covariance). The same comparison applies to each mass before an allowed average. Summing N⁴ bounded coefficients for a fixed filter, or a⁻⁶ for the compact physically normalized rotation difference, preserves sp on both fixed-P and joint K_cal=1 calendars. The preceding conditional-innovation/direct-loop and restriction errors remain exactly those in the base result. The remaining term is the correlation of *two explicitly computable finite-neighborhood observables* under the original retained continuous auxiliary marginal. A finite determinant/sum is not asserted efficient. This construction supplies no independence of separated balls, correlation bound for the retained field, positive physical transfer for the proxy, or matching of the full tuned graded hierarchy.
