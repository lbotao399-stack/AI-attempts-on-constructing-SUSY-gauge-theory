# C16 native right 90: rigorous simultaneous separator neighborhood

At k=1, s=0, let each original external SU(2) pin p_j (any tangent axis, independently of the other three) satisfy ||p_j−e0||_2≤1/575. The original conditional right-90 response ∂_k∂_s² log Z_R(k,s;p) is strictly negative on this entire product chart, with uniform upper −0.013529854370. The more conservative radius 1/600 gives uniform upper −0.162462285531. These chord radii also permit the same numerical SU(2) geodesic radii in radians (chord=2sin(theta/2)≤theta). This is a pointwise conditional sign on a verified positive-product-Haar chart, not a result about the integrated right/left coupling or the original full orbit.

## Literal native variables and effective score
Replay check.py in the previous native-interface90/proof directory after fast replay preparation. The right roster is exactly all 90 odd sites from the pinned W set (64+26). Its physical cost factors touch 326 C1 even sites plus 278 non-C1 primitive edges. Each of the four separator spins p_j has just one incident right edge, phase zero and sign +1, to a distinct source-free C1 even x_j. Keep these four even integration variables explicit. This is exact disintegration (or reversal of local analytic F conversion), not a fixed-orientation assumption; it leaves 322 positive C1 Haar weights and 310 primitive exponentials; all original interior variables, including distal fields, still integrated. There is no new outside field. Hiding these four among all C1 factors would make a naive odd-only tilt wrong.

Write effective W_p(k,s;U)=exp(kD)W_0(k,s;U), where D=sum_j <p_j-e0,x_j> is source independent. The score X=∂_k log W_0−4·322 has absolute bound 4·322+310=1598, since every C1 scalar Haar score lies in [0,8] and each primitive derivative in [-1,1]. This is a uniform underlying state bound, not an estimate of its expectation. The real anchor J0≤−1.831965197071 is linked by SHA to if90-join/verified.json.

## Original mark norms
After opening exactly those unmarked cells, the ten phase edges are unchanged: three direct phases ±1 and three marked C1 with local raw tuples (h,d,e)=(7,1,3),(7,-1,3),(7,-1,1). Each has one free odd x with positive edge and no source on x itself. At s=0 their squared argument g=|7e0+x|² is within [36,64]. For any unit common source direction n, |g'|≤2; g''=2−2e(7+x0)<0, and total |g''|≤106. Both identities follow by differentiating the original marked phases e^{ns p} for p=±1, not from setting source zero before differentiating.

Put F(g)=E_{Haar} exp(sqrt(g)t), R=F'/F, t the even spin real coordinate. For f(r)=log E exp(rt), f' in [0,1], f''=Var(t)≤1, |f'''|=|E[(t−Et)^3]|≤2. Consequently R≤1/12, |R'|≤7/864, |R''|≤(2/6³+3/6⁴+3/6⁵)/8. At k=1 define A=W_{0,s}/W_0 and U=W_{0,ss}/W_0. The direct marks have independently |a_direct|,|b_direct|≤3; the exact C1 derivative uses F(k²g(s)). Thus ||A||∞≤7/2, ||A_k||∞≤92/9, ||U−7/4||∞≤985/72, ||U_k||∞≤1229/6. The shift of U is only for norm estimates; its covariance is unchanged.

## Exact tilt transport and absence of linear leakage
Under the anchored law, simultaneous conjugation sends all imaginary four-vector spin parts by one SO(3), preserves the underlying positive angular law and X, and rotates the common source axis n. A and A_k are rank-one in n. U and U_k are even of degree ≤2 in n: local second derivatives independent of n, quadratic terms produced from pairs of first derivatives. The anchor odd expectations of A, A_k and A X are zero. On each anchored orbit, E|A|≤(7/2)/2 and E|A_k|≤(92/9)/2 (mean |n·R v|=|v|/2).

For chord radius δ at all four pins, write D=D0+D1, with scalar |D0|≤2δ² from p_{j,0}−1=−||p_j−1||²/2, linear-rotation term D1=sum <Im p_j, Im x_j>, and |D|≤b=4δ. The anchored expectation of fD1 is zero for even f chosen from 1,X,U,U_k,(U−E U)(X−E X). Indeed the product of a rank-two symmetric tensor with a rank-one rotation coefficient has zero scalar part; equivalently Haar triple rotation-matrix tensor is proportional to epsilon×epsilon and its contraction against n_i n_j vanishes. This works with four unrelated displacement axes, not only parallel perturbations. Let C=1/(1−b)≥exp(b), r=(2+8C)δ², L=r/(1−r), N=bC/(1−r). Then |exp(D)−1−D1|≤r and |Dexp(D)−D1|≤(2+16C)δ². Also E exp(D)≥1−r. Tilt differences of even means are at most L E|f−E f|. For odd means, multiply anchor-L1 bounds by N. For centered U,X product, E|centered product|≤sqrt(Var(U)Var(X))≤(985/72)1598, so covariance perturbation only needs this norm, not product of twice worst-case ranges.

For any pins, including noncentral ones, the mixed derivative uses ALL first-source contributions:
    J_p= E_p[U_k]+Cov_p(U,X+D)
         −2 E_p[A] (E_p[A_k]+Cov_p(A,X+D)).
The last product is quadratic but not generally zero off anchor. With u=985/72, M=1598, a=(7/4)N, v=1229/6, ap=92/9, four successive error caps are:
    vL
    u M(2L+L²)
    u((2+16C)δ²/(1−r)+Lb)
    2a( (ap/2)N + (7/4)M N + a M L + ((7/4)C/(1−r)+a)b ).
The first controls U_k; the second controls Cov(U,X); the third controls Cov(U,D), retaining both tilt normalization and scalar D0; the fourth controls the retained noncentral odd product. All use one common tilted law and fixed anchored moments, not separate pin/edge field averages. check.py evaluates each with exact fractions. The sum at δ=1/575 is ≤1.818435342701, giving the stated strict result. At δ=1/570 the bound becomes positive; this only defeats this sufficient bound, not the actual sign.

## Geometric measure, not global sign
One normalized SU(2) chord cap has Haar mass (2/pi) ∫₀^δ t² sqrt(1−t²/4) dt > .21 δ³ when δ≤1/4. The four-pin product chart therefore has reference mass >(0.21/575³)^4>1.48e−36. Under a strictly positive ordinary Gibbs marginal the open chart also has positive mass; no lower Gibbs mass is asserted. Its complement and left/full source-coupling terms are uncontrolled. In particular, conditional negativity on this chart cannot be substituted for negativity of an averaged (let alone signed-response) original full orbit.

Replay: python3 if90-separator/check.py. The native q90 topology+anchor are checked before the gate. No 90 replay or sampling required.
