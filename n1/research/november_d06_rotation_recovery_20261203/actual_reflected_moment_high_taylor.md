# UNREVIEWED R98 candidate: reflected-moment improvement of actual smooth high-filter Taylor errors

Issue #300 / PR #303, original strict Wilson–Majorana, operator Renko6626, native Dot root, no Codex. Input 58561f4124ec25b2ad27c12d444fca82788bb009, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same law and actual cutoff definitions as R96 high_filter_candidate.md (blob 860a756cfc5949fc66b38547be38f8ff6f031549), R97 next_high_filter_riesz_score.md (8ebdc6a2813515d7284cb9b7155c37fa005c0f14); this note changes only their Taylor-error estimate (b), not the Ward coefficient or score. Native reflected moments R94 cf11ba11c3c2b4897555913fa5e36de0b4096aee, actual exponential free d^-3 R93 97e38095f5fa689a67004e551421ca3c2316e42f, true fan linear Stokes R95 d2d8f7ce29ac3bdb404f8f8afe682192ce0c7d5e. Independently audit before publication.

Use any fixed 0<gamma<1/4, tau=beta^-gamma, R=ceil(tau^-1 log²(2+beta)), L=floor(beta^1/4), H_R exact local actual rooted links continued by identity outside R, D=H_R-H0, G=(H0-i tau)^-1, Z_R=(H_R-i tau)^-1. Both endpoint free columns bounded C in HS, all G blocks <=C k_3(z-w) where k_b(z)=(1+d(z,0))^-b. R97 uniform free symbol proof applies as m strict negative and |m|+tau>>1/N. The microscopic q_tau-q_tau,R is superpoly in beta by fixed imaginary gap, use R_phys=tau^-1 beta log(2+beta) for physical precision; no physical decay of retained marks.

## 1. Trade fixed reflected moments for site-growth powers after Holder

For every fixed p>=2 and each rooted fundamental or adjoint link at distance d from x, R94 gives actual chord L^p <=C_p beta^-1/2 (1+d)^(1-1/p), including boundedly many rectangular swaps and no independence. Here all chord estimates are for each edge, not a joint pointwise uniform small field. Consider a fan S_e of R95's at most three strips and <=C(1+d) faces. Its faces are inside C(d+1) with the common root. Each product remainder in the elementary nonabelian plaquette vs linear dA expansion has two fundamental chords; Holder at 2p costs beta^-1 d^(2-1/p), using d+1 everywhere. Thus for p>=1

    ||F_pface - (dA)_pface||_p <= C_p beta^-1/2 (1+d)^(2-1/p),
    ||F(S_e)-A_e||_p <= C_p beta^-1/2 (1+d)^(3-1/p).

Use triangle over the literal signed fan, exact discrete Stokes, no independence or new field law. For p>=2, ||A_e||_p <= C_p (1+d)^(1-1/p). Because R= o(beta^1/4), d²/sqrt(beta)=o(1) uniformly on retained edges. Hence ||F(S_e)||_p <= C_p (1+d)^(1-1/p). The global SU(2) Lie linearization error for the adjoint uses the squared fundamental chord, not center-blind smallness. Therefore for the true directed hop and deterministic linearized hop L(f)_e (including exact gamma5 and AP seam signs, f_e=F(S_e)):

    ||sqrt(beta)D_e||_p + ||L(f)_e||_p <= C_p (1+d)^(1-1/p),
    ||sqrt(beta)D_e-L(f)_e||_p <= C_p beta^-1/2 (1+d)^(3-1/p), p>=2.           (A)

## 2. Actual first/second Born proxy, error for fixed t in [1,2)

For the first Born trace, actual color identity trAd U-3=−|u|² and k_6 edge coefficients as in R96/R97. The difference of squares in actual L^t uses Holder with both L^(2t) factors, costs beta^-1/2 d^(4-1/t). Dyadic 4D shells give C beta^-1/2 R^(2-1/t). For the second term substitute one actual edge factor at a time into G L(f) G L(f) G. Use Holder at 2t for the two blocks. At the replaced end, k_3(z) times d^(3-1/(2t)) is k_(1/(2t))(z); at the other end k_3(w) times d^(1-1/(2t)) is k_(2+1/(2t))(w). The middle k_3(z-w) convolves with the latter into <=C k_(1+1/(2t))(z), since both exponents in (0,4), sum>4. Final restricted sum over z of k_(1+1/t)(z) <= C (1+R)^(3-1/t). Bounded shifts from directed neighboring hops cost constants. Thus the actual L^t error of the second free Born term at scale beta is C_t beta^-1/2 R^(3-1/t). The proxy Q(F) remains the same real signed quadratic as R97: no change of coefficient, no use of statistical independence.

## 3. Arbitrarily high finite Born expansion at fixed gamma<1/4

For any fixed j>=3, expand the jth free term into j directed hops supported within C R, with j+1 free block kernels on the closed chain from x through the hops to x, and take Holder with all j moment orders j t. Since jt>=3, (A) applies. Take max d<=C R for the j edge weights, whose product costs C_(j,t) R^(j-1/t). Each free kernel between shifted endpoints is bounded by C k_3 of the edge-base distance. Use the nonnegative truncated k_{3,R'} supported d<=R'=C'R (all relevant pairs inside shortest lift), l1 <=C R. Its self-convolution <=C k_2 globally by full infinite counting convolution. It is supported radius 2R', so its l2 squared is O(log(2+R)); Cauchy-Schwarz shows the fourfold convolution has sup <=C log(2+R). Each additional kernel (j+1−4=j−3) costs its l1 norm. The closed chain sum is therefore <=C_j R^(j−3) log(2+R). Consequently, after beta rescaling, the actual jth Born contribution in L^t is bounded by

    C_(j,t) beta^(1-j/2) R^(2j−3−1/t) log(2+R).                    (B)

No infinite Taylor expansion or small pointwise norm is assumed; j is fixed independently of beta,N. The exponent after insertion R≈beta^gamma log² is affine in j with strictly negative slope −1/2+2gamma; hence among j>=3 its largest is j=3: −1/2+gamma(3−1/t). Any finite list of log losses is absorbed into arbitrarily small fixed beta power.

For the last exact remainder expand only to some fixed j=K≥3, choose K depending on fixed gamma,t and desired beta power. The actual op norm of D has fixed L^p <=C_(p,eta) beta^-1/2 R^(1+eta) via the maximum over O(R^4) retained edges and sufficiently high fixed moment (union bound); eta>0 may be arbitrarily small, independent of beta,N. Choose eta with gamma(2+eta)<1/2. The endpoint actual column Z_R E=G E−Z_R D G E has all fixed HS moments <=C_p since ||Z_R||<=tau^-1 and tau^-1 beta^-1/2 R^(1+eta)=o(1). The exact resolvent finite identity leaves G D G D ... D Z_R with K+1 D factors and K inner free G, endpoint columns O(1). At scale beta, Holder with fixed orders (all product length fixed) gives C beta^(1−(K+1)/2) tau^-K R^((K+1)(1+eta)). Its power in beta is 1−(K+1)/2+gamma[K+(K+1)(1+eta)], slope −1/2+gamma(2+eta)<0. Thus choose K sufficiently large for this to be smaller than any specified power. This identity uses the unexpanded real Z_R on every field and only the imaginary gap, not bare signed bad inverse.

Combining (A),(B) and both truncation radii, the new candidate Taylor-only error is

    ||beta(q_tau−s_tau)−Q(F)||_t <= C_(gamma,t,eps) beta^(−1/2+gamma(3−1/t)+eps) for fixed 1<=t<2, 0<gamma<1/4.

It tends to zero for gamma<1/[2(3−1/t)], approaching 1/5 at t→2, 1/4 at t=1. Compared to R97 (b)'s rough cubic R³ this is new, from actual reflected moment powers and finite free-chain convolution. The *R97 quadratic coefficient l1* remains O(R), hence its own Ward score approximation only shrinks for gamma<1/8 without a further cancellation. A separate chiral-coefficient candidate could in principle remove that linear R loss: then combine the two estimates and interpolate t→2 against the actual polynomial sup to pay positive L² powers for any fixed gamma<1/5 (NO assertion without independent review of that separate coefficient argument). Physical compact Haar addback remains exact for proper-hypercube/gauge averaged scores; the residual's far covariance still open. No claim about tuned mass, D06 closure, score or external review.
