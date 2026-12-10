# R117 — Original Wilson pure site Hessian: exponentially accurate nonbacktracking rational multiplier approximation, with actual all-spin hard bounds

Issue #300 / PR #303 D06, original Wilson–Majorana only, human Renko6626, native Dot Astra independent author lane; input head `43d94fd18262b44bb010bc505b5ba36d02b9b74c`, live main `30547abd7e244914dc7db866fa854e93794b83bb`; no Codex. Frozen criterion input `496b64b7c802cf87e13431a8b22630ea45a352a2`. This is an analytical candidate for the actual **remaining pure Fκ site Hessian** coefficient in R114 Eq.(3), and an anchored rational one-sided source class. It does not claim the full mixed/overlap E14 or the noncontact soft Ward and physical angular mass. Independent source and analytic review required.

We use the unchanged actual all-slab Majorana transfer `all_slab_majorana_transfer.md` blob `e43f6139774cd87ca54f764fa8f9705667c8726c` Eqs.(4),(9),(11),(13),(14); source-transfer theorem blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5` Eqs.(4),(8),(19)–(24); R113 relative electric derivative and thermal moments `1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b`; R114 actual clover site Hessian `b225da5a1794616ac3e306167d042ed2cbebcaf9` Eq.(2)–(3); R116 bandwidth and two-placement theorem `08adb4dee4839c4e14df91edc954df05e4445e87` §§3–4. The actual midpoint X=K^(1/2) C K^(1/2), site T=J* K J, C=vFκ=JJ*, Y=J*K^(1/2) are the same original Gauss-restricted positive ordinary AP thermal trace. No inverse K on the entire rational multiplier. The calendar is exactly K_cal=1, β=4 log N with even sufficiently large compatible periods (in particular no spatial period 2); strict negative subpole m=O(1/β), κ=1/[2(4+m)]→1/8. The uniform original signed-TV bound and single-cut joint spin MGF of R116 §3 apply only in their stipulated original calendar. No result for arbitrary K_cal or arbitrary fixed κ<1/6 stated here.

## 1. Nonbacktracking expansion preserves the actual AP links

Write S=Σ_(three spatial i)(T_i+T_i*) on the one-particle space of the original B=I−κS. Every labeled oriented step carries a signed unitary adjoint parallel transport, including the exact AP seam. Its reverse is the adjoint, so immediate reverse transports cancel exactly even on a seam. Let N_l be the sum over paths of l labeled steps without an immediate reverse (N_0=I). Directly prepend a step: N_1=S, N_2=S²−6I; N_l=S N_(l−1)−5N_(l−2) for l≥3 (after the immediate cancellation the remaining nonbacktracking path excludes one direction at that vertex, leaving five choices). These identities do not assume commuting links. Thus
```
 (I−s S+5s² I) Σ_(l≥0) s^l N_l = (1−s²) I,
 κ=s/(1+5s²),   B^-1 = (1+5s²)/(1−s²) Σ_(l≥0) s^l N_l .
```
Take the small positive root s(κ)=(1−sqrt(1−20κ²))/(10κ). Since κ→1/8 and (7/50)/(1+5(7/50)^2)>1/8, eventually s≤7/50=.14. Each word path coefficient has norm at most 1 before its scalar weight; starting at any site there are at most 6·5^(l−1) choices. Consequently convergence in operator norm and in every fixed anchored path-row absolute weighted sum below follows directly from 5s≤.7 (not the larger naive Neumann 6κ). Gauging a path transforms only its endpoints, so truncating by length maintains all endpoint covariance and complete contracted invariance.

## 2. Strong all-spin ratio, no block-overlap factor and no repeated per-edge TV cost

Let k_j be the original electric eigenvalue proportional to I_(2j+1)(β), j≥0 half-integral. Improve the R113 elementary recurrence ratio to
```
 I_n/I_(n+1) ≤ exp(asinh((n+1)/β)) ≤ exp((n+1)/β),  n≥1.
```
Here is a proof from the positive entire defining series. r_n=I_(n+1)/I_n satisfies r_n'=1−(2n+1)r_n/β−r_n² by the derivative and recurrence identities (termwise derivation suffices). Let l=β/(n+1+sqrt((n+1)^2+β²)). It solves 1−2(n+1)l/β−l²=0, so the r_n ODE at r_n=l is l/β, larger than l'=(n+1)l/(β sqrt((n+1)^2+β²)) for β>0. The two power series near zero are r_n=β/[2(n+1)]−β³/[8(n+1)^2(n+2)]+O(β^5) and l=β/[2(n+1)]−β³/[8(n+1)^3]+O(β^5); thus r_n>l initially. A first downward crossing contradicts the strictly larger ODE slope there. Positivity and monotonicity in n from R113 then give, for any integer d≥0 (an adjoint degree shift),
```
 k_j/k_(j+d), k_(max(0,j−d))/k_j ≤ exp((4jd+2d²+3d)/β).      (A)
```
The upward ratio sums n+1=2j+2,...,2j+2d+1; downward uses a subset of smaller indices. Half-integer fixed shifts may be rounded upwards. This is an all-spin bound, not a Gaussian approximation in j.

R116 §3's rectangular Abel argument, applied on the *full* electric/Fock Hilbert space first, gives both squared electric relative norms of a bounded matrix multiplier M with link degrees d_e and norm≤L_M on a physical input ψ:
```
 ||K^-1/2 M K^1/2 ψ||², ||K^1/2 M K^-1/2 ψ||²
   ≤ L_M² Σ_{j} ∏_e exp((4j_e d_e+2d_e²+3d_e)/β) ||Π_j ψ||².   (B)
```
Here the latter formula on finite spin core extends to its natural weighted norm completion. Individual terms need not preserve Gauss, and (B) is an ordinary full-space norm estimate on physical inputs, not a trace swap on charged intermediate states. The exact R116 simultaneous spin moment on one vacant original cut is, for any finite touched set and nonnegative real z_e,
```
 ν_X(∏_e M_(j_e)(z_e)) ≤ (1+sp) exp[β Σ_e(cosh(z_e/2)−1)],
 M_j(z)=(2j+1)^−1 Σ_(m=−j)^j exp(zm).
```
It uses the continued central Wilson kernel on each touched edge, and the actual total variation just ONCE, not one constant per visited edge. We now require a character comparison with no fixed cost for every minimally visited edge.

Write t=4d/β. For j>0 the fraction of magnetic substates m≥(1−δ)j is at least δ/4: floor(δj)+1≥δj, 2j+1≤4j. For j=0 everything is 1. Also M_j(z)≥1+z² j(j+1)/6≥1+(zj)²/6 by averaging the even cosh expansion (the elementary magnetic second moment is j(j+1)/3). Set ε=β^(-1/8).
* Small visits 1≤d≤β^(1/4): take z=t/ε. For y=zj≤12, log(1+y²/6)≥y²/(6+y²)≥y²/150; εy−y²/150≤38 ε². For y≥12 use M_j(z)≥e^(y/2)/8; then εy−log M_j(z)≤−(.5−ε)y+log8≤0 for ε≤.3. Thus e^(tj)≤e^(38ε²) M_j(t/ε). The combined logarithm of the thermal-NORM price (square root of (B) after the MGF), per such edge, including (A)'s deterministic factor, is bounded by C β^(-1/4)d or smaller: β(cosh(z/2)−1)≤C d² β^(-3/4)≤C d β^(-1/2), and (d²+d)/β≤C d β^(-3/4). The character prefactor per edge is O(β^(-1/4)), which is the crucial vanishing, rather than a fixed >1 factor repeated along the path.
* Large visits d>β^(1/4): take z=t/.95; by δ=.05, e^(tj)≤80 M_j(z). If d/β≤.28 then z/2≤.59<.6. For |u|≤.6, cosh u−1≤.52 u², directly from the even power series (the remainder after u²/2 bounded by u⁴/[24(1−.36/30)]). Hence the thermal norm logarithm from (A) and MGF, apart from log80/2+3d/(2β), is at most
```
   [1 + (1/2)·.52·(2/.95)^2] d²/β < 2.2 d²/β .
```
The per-edge log80/2 is O(β^(-1/4)d) in this regime. Edges d=0 are omitted. For all touched links satisfying max d/β≤.28, therefore
```
  log(thermal norm of either electric-relative M /L_M)
     ≤ O(β^(-1/4)) Σ d_e + 2.2 Σ d_e²/β + O(1).        (C)
```
The O(1) includes the single total variation square root. No fixed growth factor per distinct touched edge survives.

The argument also covers bounded fixed-order raw angular derivatives on a term. Write the raw operator in normal order M D_word. Left/right Haar generators commute with the scalar K, preserve their one-link spin blocks, have norm≤C(1+j_e), and the word affects a fixed number of links (which may be at path endpoints). Applying the Abel bound to D_wordψ then bounds its squared spin factor by polyβ times exp(Σ_{e in word} j_e/β), using (1+j)^p≤C_p β^p exp(j/β) for any fixed p. Absorb it by increasing each such d_e by one in (A)'s upper bound. For the adjoint normal-order the fixed derivative word through M*, applying ordinary product rule. Each fixed derivative of a path multiplier has the same representation bandwidth, with at most polynomial-in-total-length cost (one or more differentiated factors among visits); fixed derivative coefficients and fixed-degree extras cost fixed constants. Thus (C) holds up to polyβ and polynomial-in-length factors with total degrees enlarged by only a bounded number. These statements need no projector inside a raw charged word.

## 3. Weighted revisits are summable, enough for a growing physical-rate cutoff

We must not pretend that a long path visits each edge at most once. For any NB word on a sufficiently large even cubic torus the successive uses of the same **stored unoriented edge** are separated by at least four steps: same orientation requires an alternate path of at least three steps, reverse orientation needs a cycle from the arrival endpoint not immediately retracing (length≥4 before the reverse step). Bipartite parity excludes odd cycles and N≥4 excludes parallel-edge 2-cycles. Between a recorded traversal of a specified edge e and its next use at step k≥4, there are at most 5^(k−2) possible NB prefixes to be summed: choose first k−2 steps (≤5 choices each after the previous step); the next step must reach one of the two endpoints to allow the final traversal. Exactly one of the endpoints has the required parity, and its edge from the chosen position, if present, is unique. The final crossing is then fixed. This bound need not be sharp.

Use auxiliary NB fugacity q=.144=18/125, so 5q=.72. The return generating function for a specified visited edge is at most
```
 R_q=Σ_(k≥4) 5^(k−2) q^k = (5q)^4/[25(1−5q)] ,
 13 R_q<1.                                                  (D)
```
In particular it remains summable after price 13 for each return. To bound max multiplicity, for a nonempty word w put m_e(w)=number of its traversals of e and m(w)=max_e m_e(w). Then 13^m(w)≤Σ_{e used} 13^m_e(w). For each marked used edge split the word at its first traversal: the unrestricted first prefix (including first crossing) has total q-weight at most Σ_(l≥1)6·5^(l−1)q^l, regardless of starting point (drop the condition of first visit to that edge in the upper bound). That prefix identifies the marked edge. Each successive traversal costs at most 13 R_q (allowing extra visits only enlarges the bound of the exact successive-return segment); terminal no-return continuation has weight at most 1/(1−5q) since the preceding orientation is fixed. Therefore the whole weighted sum of paths starting at any prescribed point is bounded by a universal constant including the empty path, independently of volume:
```
 Σ_w q^len(w) 13^m(w) ≤ 1 + [6q/(1−5q)]·13/(1−13 R_q)/(1−5q).
```
A fixed number of NB paths with prescribed or linked endpoints has the same bound to a fixed power after relaxing endpoint constraints and nesting these sums; if the start of a leg is an endpoint of another, its uniform per-start bound suffices. Distinct closed path traces rooted at differentiated links are included. For a collection of paths total length l, max of total edge multiplicities is ≤ sum of their individual maxima; 13^max thus costs at most the product of these weights. Fixed polynomial factors of length become harmless by keeping a strictly smaller coefficient fugacity than q.

Choose L=floor(1.1 β) as total-length truncation. All terms below have a bounded number of NB legs. Their total degrees satisfy Σ d_e≤l+C_0 and max d_e≤l/4+C_0, including fixed-degree endpoint factors and fixed derivative-word spin absorption. Thus eventually max d/β≤.28, and by (C)
```
 2.2 Σ d_e²/β ≤ 2.2 (l+C_0) max d/β < 2.5 max d .
```
Use exp(2.5)<13 and absorb the bounded offsets into a fixed constant. For all sufficiently large β the o(1) per-degree term in (C) can be absorbed into a fugacity s_1=.142 greater than s≤.14 and smaller than q=.144. The actual thermal norm of a length-l collection of path terms with its scalar s^l coefficients is thus summable by the q-weighted bound, with further factor (s_1/q)^l. Any fixed l-power (from coefficients, derivative product rules, or the number of ways to allocate length among fixed legs) is absorbed in the exponential decay. This proves exponential shell bounds in total length for **both** electric relative thermal norms, uniformly β and volume up to polyβ; not merely their anchorwise boundedness.

Without inverse-electric conjugation the raw path sums have simpler sup tails from (5s)^l≤.7^l for all l. On the chosen calendar, the squared tail beyond L costs
```
  polyβ · .7^(2L) ≤ polyβ · exp[−2.2 log(10/7) β]
                      = O(polyβ · N^(−3−δ))
```
for some δ>0, since log(10/7)> 6/17 (atanh series), 2.2·6/17>3/4 and β=4logN. Floors and bounded endpoint factors have no effect. This is the concrete physical-rate margin missing from fixed-order inverse-log approximants. The cutoff L is an approximation of source coefficients only, not a truncation of the original ensemble/spin trace.

## 4. Actual rational Hessian class: source expansion, locality, hard budget

Put r=2κ (not the NB fugacity), F=L_pair det B Γ(M), followed by L_pair*, with M=r B^-1; i.e. F=L_pair(det B) Γ(M)L_pair*, where L_pair=exp[−c^T A c/(2r)] as in the immutable source. For D a fixed raw angular derivative at a differentiated link, the exact left logarithmic derivative M_D=(D F)F^-1 is
```
 M_D=(D log det B)I+(D L_pair)L_pair^-1
      + L_pair dΓ((D M)M^-1) L_pair^-1
      + L_pair Γ(M) [(D L_pair*) (L_pair*)^-1] Γ(M)^-1 L_pair^-1 .
```
Here D log det B=Tr(B^-1 DB), (D M) M^-1=−B^-1 DB, and (D L_pair)L_pair^-1 is a bare annihilator pair with coefficient DA; likewise the right factor derivative is a creator pair with coefficient DA†. This follows directly from exterior powers and commuting same-type even CAR pair exponents, without introducing the norm of the full Γ or L. Conjugation by Γ(M) maps each creator to a linear combination with coefficient M (transpose according to canonical index order), thus introduces two B^-1 legs in the last term. Conjugation by L_pair maps creators by c†→c†+(A/r)c and leaves annihilators unchanged; all added coefficient factors have fixed-neighbor support and finite adjoint degree. Each raw DB,DA, or any fixed higher derivative is a finite-rank local stencil anchored at the differentiated stored link. Thus the first term expands as a finite-dimensional trace over indices adjacent to that link, with a B^-1 path from one such index to the other; the number of spin/color endpoint choices is fixed. The number operator term similarly has one B^-1 leg ending at a local DB index, with at most one unrestricted endpoint (its opposite end, not a free volume sum). Pair coefficient has two legs attached to the local DA† indices, again each unrestricted endpoint reached by a path from that bounded anchor (use B^-1=B^-* on real links to reverse orientation when needed). Each individual path product has unitary spin-color transport norm ≤1, so the finite-rank endpoint contraction into fixed-degree CAR has operator norm bounded by a fixed constant, independent of path length, volume and β: use ||c(u)||≤||u||₂ and fixed endpoint fiber dimension, not summing 3^l scalar color products separately. All raw A coefficients/derivatives are bounded because r stays in a fixed compact interior interval. Derivatives of B^-1 use D B^-1=−B^-1(DB)B^-1 and Leibniz, so insert only additional boundedly many anchored path legs, or equivalently one can differentiate the series with polynomial path-count cost.

Now for the matched commuting real angular derivatives D=P_i^a, E=P_j^a of R114 Eq.(3) write
```
 M_DE=(DE F)F^-1 = D M_E + M_E M_D .
```
Here DE acts on the multiplier F; all terms above remain a bounded-degree even CAR polynomial times a finite sum of path monomials with bounded number of B^-1 legs linked to the common anchor x, fixed coefficient factors at endpoints, and bounded operator norm per path. The derivative D E F of positive F is selfadjoint pointwise, so for the actual pure Fκ Hessian S_x=v Σ_a (P_i^a P_j^a F) [multiplier] we have
```
 V_x=Σ_a M_DE ,   S_x=V_x C=C V_x*, 
 h_x=J^-1 S_x J^{-*}=J^-1 V_x J .
```
Gauge invariance is exact for the full sum: P_i,P_j transform covariantly in the same adjoint color at x (plus signs on outgoing/incoming as in R114), local DB/DA have the same tensor transformation, and all length truncations B^-1_{≤l} are covariant path kernels. Expand V_x into those path monomials, retaining all terms with total NB length ≤L. The resulting V_x^(L) is invariant, fixed finite degree at every finite cutoff (degree grows with β, do NOT use R116's fixed-degree constant). Let
```
 a_x^(L)=J^-1 V_x^(L) J,    b_x^(L)=K^1/2 V_x^(L) K^-1/2 ,
 H_x^(L)=(a_x^(L)+(a_x^(L))*)/2 .
```
The exact finite-cutoff eigenbasis relation and positive pair difference of R116 §4 apply to invariant profile sums with V_x^(L): they do not require fixed degree if their actual two commutator rows are bounded. For the b-row, split by total path length l. A term lies entirely in the radius O(l+1) ball about x, including all path and raw CAR supports and possible fixed-order derivative words. The electric relative b of each term is still supported on its raw gauge-link/Fock support (K factorizes over links, identity on Fock), and disjoint even terms commute exactly on the smooth core. The preceding exponential shell bounds in actual thermal L² for b_x,l and its adjoint then show
```
 |ν_X([b_x^(L),(b_y^(L))*])| ≤ polyβ exp(−c dist(x,y)).
```
Indeed only pairs with l+l'+O(1)≥dist can have overlapping supports; each commutator expectation costs at most the product of the two corresponding thermal L² norms, including if individual raw terms are charged (full-space Cauchy–Schwarz on physical eigenvectors, no charged-sector trace swap). Sum the geometric shell weights. This gives a row sum independent of growing cutoff L and transverse volume.

For the a-row and residual, conjugation by J acts trivially on scalar gauge-multiplication coefficients and transforms a fixed number of bare canonical generators by linear kernels with uniform norm and exponentially small off-ball tails, as in R114 fermion-cut proof blob `2d7a5daf86fe543cfc5402acaba997f11c594f40` §2. In particular each conjugated path term has norm≤fixed times its raw s^l coefficient, still even, and approximates in a ball about x of radius O(l+1)+R with error O(s^l exp(−cR)). Distant Fock commutators are exponentially small by disjoint even CAR. If a fixed-order raw differential word is included, J^-1 D J=D+G_D with R113 local relative coefficient bounds; fixed derivatives of those relative coefficients and of the conjugate linear CAR kernels are exponentially small when they act on a far link. For the latter assertion expand B±1/2 by the same absolutely convergent fixed-strip binomial series, exactly the R113 argument for relative derivatives: a distant designated derivative inserts a finite-rank local hop and can contribute only via a path from the generator's site to that distant link, with fixed-polynomial multiplicity and geometric tail. For the path multiplier itself a cross derivative vanishes unless the differentiated link lies on its path/endpoint support. Normal ordering commutators across disjoint path/derivative support leaves only these cross derivatives or distant even-Fock coefficient commutators (all go to zero exponentially in added separation). The remaining raw derivatives have fixed total order on a fixed number of links per path term and cost polyβ in actual T thermal norm by R113's invariant Casimir moments and Hölder/Young (uniform in placement of these links, even if individual derivatives leave the physical sector). Sum raw path counts with .7^l and choose disjoint approximant balls when l+l'+O(1) is smaller than the inter-anchor distance; otherwise crude geometric tail. This proves the identical summable row for ν_T([a_x^(L),(a_y^(L))*]), without any volume-uniform bound on J itself. These derivative qualifications cover an arbitrary fixed finite sum of anchored path monomials M_w D_word with fixed-order derivatives and invariant length truncations, boundedly many path legs connected to the anchor, fixed-degree/link endpoint and CAR factors (allow polynomial β). They do not cover arbitrary nonlocal rational multipliers.

For normalized real spatial profile φ, R116's positive spectral commutator-difference and hard paired-arc bound now give exactly (up to harmless 1/2)
```
 0≤ ĉ_(H^L H^L)(u) ≤ polyβ ||φ||²,      z(u)=2−2cos u≥c*>0 .
  D_(H^L)=c_(H^L H^L)(0)−c_(H^L H^L)(1) ≤ polyβ ||φ||² .
```
The second line follows from the same R116 positive pair difference because the self f-sum weight (1−q)(1−q^(N−1)) is bounded by (1−q)(1−q^N); it does not rely on inverting the hard spectral bound. No naked inverse K is applied to the untruncated multiplier (which can have the complex pole of R116 §2). For the actual h_x, residual r_x=h_x−H_x^L has sup norm O(polyβ .7^L), by the raw geometric series and bounded J conjugation of fixed-degree CAR. For a general fixed-order differential word the same site thermal L² bound follows instead from the stated fixed moments; the true Hermitian source h=(a+a*)/2 must be defined, and its residual controlled as a form on smooth physical eigenvectors. Thus by spectral positive self covariance splitting and the hard bound by centered equal-clock second moment, normalized lattice Parseval over transverse sine/cosine profiles yields
```
 V_s^-1 Σ_{|p|≤CW} ĉ_(hh)(u,p)
    ≤ polyβ [W³+.7^(2L)] ≤ polyβ W³       (W≥c/N).
```
Proof: the per-p approximate self term is bounded above, the self spectrum of the residual at nonzero hard u is nonnegative and ≤C_c times its equal-clock centered variance by the R113 paired arc. The sum of that variance over the FULL transverse Fourier grid (sine+cosine) equals the per-site residual variance averaged over sites by Parseval, irrespective of unproved residual correlations. Then use §3's physical-rate tail. This is lattice L¹ uniform in the actual physical hard window, not necessarily a pointwise hard bound of the exact residual at each p. For a complex Fourier profile, write H_p=H_cos+iH_sin and H_−p=H_cos−iH_sin. To avoid assuming separate spatial/clock reflection symmetry, bound the extra ordered mixed terms by the exact R114 mixed paired arc (same R114 fermion-cut proof §3), using the just-proved f-sum D for the sine/cosine profiles and the local equal-time commutator. The same positive square split/Parseval argument bounds the soft-grid sum of D for the exact h by polyβ[W³+.7^(2L)], since D_r≤c_rr(0). Cauchy–Schwarz over the soft grid then pays sqrt(D_cos D_sin). The actual exact relative commutator [h_x,h_y] has a summable spatial row by the untruncated site localization argument above (no inverse K); its profile price is polyβ per p, and hence polyβ W³ over the soft grid. Thus the absolute lattice L¹ statement applies to the complex-momentum physical self covariance too, including ordered endpoints and without needing cross Fourier positivity. The truncation algorithm is analytic, not applied in the physical regulator.

## 5. Literal same-slice Hessian contact on the original isolated source

The previous bound at distinct time cuts is the genuine single-site insertion K^(1/2) S_x K^(1/2)=Y*h_xY with external placement as in R114 Eq.(2)–(3); the true same-slice product need not equal h_xh_y. For raw disjoint derivative stencils x,y, the original source jets factor in the spatial action because all differentiated links are distinct and raw gauge-dependent one-particle hopping is link-local. Thus the literal independent second jets at that slice give v D_x E_x D_y E_y F, not the product of dressed site marks. This includes the second derivative of the action under the angle flow; if using an affine raw hopping coordinate, the difference is that raw support's extra local first-jet derivative (one-particle second-angle variation), still in the same anchored class or kept as the literal contact, as R116 §4.3 requires. For each matched color pair set V_y=M_(D_y E_y). Then on the common actual smooth core
```
 (D_x E_x D_y E_y F) F^-1
     = V_y V_x + (D_x E_x V_y)
          +(E_x V_y) M_(D_x) + (D_x V_y) M_(E_x).
```
All mixed distant derivatives of V_y have operator-norm O(polyβ e^(−c dist)) after J conjugation: in the NB expansion a raw angular derivative at x acts only on a path or local endpoint reaching that link. The fixed derivative count costs at most polynomial in total length, so geometric tail proves this, and local M_D remain bounded. Hence the exact relative same-slice source map differs from h_y h_x by a summable exponential spatial row; the order of h_x,h_y likewise differs by exponentially small distant commutators of conjugated path coefficients, as above. For overlapping raw stencils the actual finite-rank local derivatives (through up to fourth order for joint second jets) have uniformly bounded relative norms by the same path expansion and CAR argument, or R113's fixed-order relative-J derivative estimates. If one keeps literal products of two angular source polynomials rather than their fourth derivative, additional raw repeated-hit terms have fixed local stencil and are bounded by those same supported finite-rank variation estimates. Centering makes no difference since single-mark means agree. Thus the true SAME-SLICE difference costs ≤polyβ per normalized spatial profile at every hard u (absolute contact, not a transfer-positivity assumption). This pays the stated isolated pure Fκ Hessian's hard lattice L¹. It does not identify products of different reduced E14 components at overlapping original temporal stencils; those need their own contact audit.

The crossed Fκ/v terms and pure scalar v term were independently paid in R116/R113, rather than repeated here. All three thus have hard suppliers on their specified isolated rosters; the remaining complete E14 cross-collision and noncontact physical angular/soft estimates remain unproved. There is no change to G obstructions, D06 score, owner, tuned trajectory or D10. The argument also supplies a modular estimate for a **Hermitian** one-side source with the above anchored rational raw operator (its exact full invariant source map and contact must be verified separately); it is not a generic CP sandwich theorem or a claim of full analyticity of inverse electric on rational multipliers.

## 6. Verification scope

Companion finite Lean and exact Python cover the finite NB resolvent recurrence (actual signed noncommuting transport), visit counting/return budget constants, Bessel comparison algebra, character budget arithmetic, exact Gaussian derivative placement finite fixtures and source product Leibniz. The analytical all-spin first-crossing comparison, weighted path count, original thermal operator argument and continuum-rate tail are mathematical arguments above; not a blanket formal verification of the original analytic transfer.

Native author replay (strict Lean 4.36/mathlib):
```
ROOT="$PWD"; cd lean-tools/audit
export PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH"
lake env lean -t0 -DwarningAsError=true "$ROOT/r117_research/Sandwich117.lean"
cd "$ROOT"; python3 -I -B r117_research/verify_sandwich117.py
```
Both exited 0. Lean checks 17 declarations, only propext, Classical.choice, Quot.sound or fewer, no sorryAx. Exact Python passes 666 signed noncommuting NB row coefficients on original AP cubic tori, 72 unoriented-edge revisit counting bounds, 4200 Bessel formal/shift coefficients, 800 magnetic-state fraction bounds, 54 full Gaussian/CAR derivative jets (all occupations), and rational budget constants. Neither finite program certifies the analytical steps beyond its explicit algebra.
