# R127: a genuine two-dimensional plane test for the complete double-odd V, and a sharp locality/RP inference limit

D06 Issue #300 / PR #303, original Wilson–Majorana, human Renko6626, native Dot root author, no Codex. Input head 381729804aa84c558ad1c9e83e4a4eabf4c2e958, live main 30547abd7e244914dc7db866fa854e93794b83bb, frozen catalog 496b64b7c802cf87e13431a8b22630ea45a352a2. Same original all-AP real normalized law, strict inner subpole, beta=4 log N; statements are for per-mass centered readings in the admitted common selected/averaged regime. This is a sufficient physically local plane test for the actual shear component, plus an explicit non-Wilson inference limitation. Neither is scalar mass, complete rotation recovery, or a G obstruction.

## 1. Simultaneous fixed-width odd-clock absorption

Let C(u,p_s,p_r,p_t) denote the full real literal self symbol of V_s^tau = Q({V_f,gamma_tau H_tau^dagger}/4), including both chronological placements and all original contacts. Inputs: fsum125 blob 3574ea0e2fa377bf45cc2790413b03ce811d15f9 and its review; clock126 aad9083e3743290b66cdbf5f28c00be2fcf77dfd with clock_cumulative_review126; transverse126 52d875857ae6831d2d89666d80f4e6a7a3fdc942 and its review; strand126 fe5dcc548e258e2e7fdee27c526aa12cb5ed6765. Keep the **literal original V**, not a path-expanded non-reflection-invariant summand.

By the same actual compatible positive Wick Gram plus screened direct row as R126, F=C+M>=0 on the full genuine Fourier grid with M=poly(beta), a single uniform contact-price constant. Translation and the exact all-AP Pin parities make it real and separately even in the two odd-axis frequencies. Here s is odd about the spatial bond midpoint (R125), tau is odd about the temporal site (R126), and either unused axis r,t is even about its site (R126). In either odd direction the literal source itself has **fixed** slab thickness d_i: only the original s and tau nearest-neighbor shifts occur. At disjoint slab lags, at each remaining real paired transverse Fourier profile, its actual positive physical transfer gives a nonpositive inverse-Fourier coefficient, including both thermal arcs and the tied sector. The midpoint parity is about the anchor's own center, so there is no leftover translation phase in the self. As in clock126, positive F and the near finite support imply
```
 F(u,p_s,p_r,p_t) <= C_tau Avg_u F(u,p_s,p_r,p_t),
 F(u,p_s,p_r,p_t) <= C_s Avg_s F(u,p_s,p_r,p_t),
 C_i=2(2d_i-1).
```
Here Avg_i is N^-1 times the full sum in the indicated coordinate. These inequalities do NOT require joint transfer positivity or simultaneous diagonalization on different geometric axes. They are pointwise inequalities for the same nonnegative real F; the second can be applied at every u' in the first average. Hence
```
 F(u,p_s,p_r,p_t) <= C_tau C_s F_plane(p_r,p_t),
 F_plane=Avg_u Avg_s F >= 0.                                    (1)
```
There is no volume factor in the product and no multiplication of two gap estimates. A direct inverse Fourier transform in the two averaged coordinates identifies F_plane as the 2D Fourier symbol of the **full actual** fixed (tau,s) anchor-plane covariance C_real(0,0,h_r,h_t) plus M delta_(h_r,h_t=0). The s lower-end anchor and tau site anchor are kept as in the literal source. This operation does not truncate the physical source, the transfer Hilbert space, or the probability law.

Use I_W the symmetric native bins |p|<=c0 W with fixed c0, W>=c/N, W small. Write w=|I_W|/N ~ W and
```
 J(W)=N^-2 sum_(r,t in I_W) F_plane(r,t).
```
For an arbitrary spatial s interval I_s with w_s=|I_s|/N, any unused-axis symmetric sets I_r,I_t, and any fixed time bin u, (1) and |C|<=F+M give exactly
```
 H(u;I_s,I_r,I_t) <= C_tau C_s w_s N^-2 sum_(r in I_r,t in I_t)
                                          F_plane(r,t)
                         + M w_s w_r w_t.                       (2)
```
In particular H_V(u,W)<=C W J(W)+poly(beta) W^3 at *all* time bins. This is a genuine reduction from hard transverse momentum to a two-dimensional fixed-anchor **local plane** susceptibility. It is sufficient, not claimed necessary (a positive symbol can vanish in the soft s window even when its full s mean is large).

As well, the actual R126 cold/hot analysis extends without changing its orientation/mask. The cold compatible pointwise hard-profile local gate underlying the W^3 hard-window price sums on any rectangular window with product w_s w_r w_t. Its accepted far-midpoint approximation has a separate whole-grid squared price O(poly(beta) N^-3.01312) (R123 gate123 section 1, R122 jsharp122 section 4 / R121 middle121 section 3, amplitude exp(-.37664 beta)); every box containing at least one native bin on each axis has product >=N^-3. The tiny R118 deep raw tail is separately poly(beta) N^-4.8 on the whole transverse grid. Keep these distinct before absorbing both into the product. On the short hot complete oddified mark, its own s-width O(beta) negative-slab bound still gives w_s times its entire fixed-hard-u spatial self sum O(poly(beta) N^-gamma); the unsuppressed direct overlap/innovation row costs the product of the three widths. This is the same proof (no multiplication of prices for different residuals) and extends after the original full literal odd tau hard-complement absorption for any nonempty box:
```
 H(u;I_s,I_r,I_t) <= poly(beta)[w_s w_r w_t+w_s N^-gamma],
 gamma=0.001513794437846899648...,                              (3)
```
where w_i>=1/N, with both whole-grid tails already absorbed into the product. Take I_s full, I_r=I_t=I_W. Average in u and use F<=|C|+M. This pays J(W)<=poly(beta)(W^2+N^-gamma). For the actual plane positive difference, hold p_t fixed, average the R126 positive r spectral measure over u,p_s (a convex combination, still nonnegative at the same mass), and then integrate in p_t. With the hard nodes and B_I(q) of transverse126, all 1-q>=beta^-A pay O_A(poly(beta) W^2). The remaining test is the **one-dimensional** outer p_t sum of the true averaged ultralow r-gap and tied weights, plus known product error. Do not infer cancellation of the remaining positive measure or a joint r,t spectral measure.

## 2. A physically localized block-variance supplier with no full-volume profile

Let b=floor(kappa/W), where the fixed kappa>0 is sufficiently small that b<=N/4 and c0 b W<=1/2. In the cofinal small-W window b~W^-1. On the fixed (tau,s) plane take the normalized real source
```
 A_b = b^-1 sum_(0<=j,k<b) [ V_(tau,s,j,k) - its mean].
```
The coefficient vector has squared norm one (b^2 terms). Its Fourier multiplier is the product of two one-axis normalized block factors. Put D_b(v)=sum_(j=0)^(b-1) exp(i j v). Then |hat f(r,t)|^2=|D_b(r) D_b(t)|^2/b^2. On I_W, Re D_b(v)>=b cos(1/2)>=b/2, so |hat f|^2>=b^2/16. Fourier orthogonality on the actual finite grid gives
```
 <A_b A_b>_connected,original + M
     = N^-2 sum_(r,t) |hat f(r,t)|^2 F_plane(r,t) >= b^2 J(W)/16.
```
This is the original joint Grassmann reading including overlaps, not a variance of a new positive compact-field source. The +M shift was previously justified for the literal covariance; its coefficient is exactly one by Parseval. Consequently a uniform upper bound by poly(beta) of this single actual, two-dimensional normalized block self (plus the already paid M), for b up to a fixed fraction of N, suffices for the desired O(poly(beta)W^3) hard and all-clock budget of V. More specifically any upper poly(beta)(1+b^2 delta_N) improves the full partial error to W delta_N, and a genuine delta_N=O(poly(beta)N^-2) suffices at the minimum window. This is a finite-cutoff real-space formulation with no high transverse plane-wave profile, no inverse electric operator and no inferred continuum dispersion. A negative conclusion about an abstract transfer need not rule out a proof of this actual plane variance.

## 3. Sharp positive finite-range comparator: double-odd and all-axis transfer hypotheses do not pay the plane

Here is an explicitly different statistical model, NOT a Wilson or SYM counterexample. It shows why it is unsafe to infer the new plane test solely from the two odd parities, even one-slice positivity on r,t, hard-r bounds, locality and hypercubic symmetry.

Take an even N>=8 four-torus. For each ordered pair of coordinates (tau,s), use independent classical zero-field spin planes in the other two coordinates r,t. Within each plane, spins sigma_{i,j}(r,t) in {-1,1} have ordinary periodic ferromagnetic 2D nearest-neighbor Ising weight exp[J sum_(e) sigma_x sigma_y], J=beta=4 log N. Different i,j planes are independent. If a hypercubically invariant law with the entire orientation family is desired, take six independent species indexed by unordered complementary coordinate pairs, each with its corresponding plane action; axis permutations permute species. All densities are strictly positive and finite-range, no shared hidden global variables. For r or t transfer the symmetric matrix has form D K D with D>0 real diagonal, K the tensor power of the two-by-two matrix proportional to [[1,e^-2J],[e^-2J,1]], hence strictly positive definite. For tau or s the independent slices have rank-one positive transfer. The product all-species transfer is positive in every axis. Thus both physical arcs are available exactly; no negative matrix or signed measure is used.

For a chosen orientation use its one species. Define a local real scalar-valued oriented source at (i,j,r,t)
```
 Y = eta_N [sigma_(i-1,j)(r,t) sigma_(i+1,j+1)(r,t)
             - sigma_(i-1,j+1)(r,t) sigma_(i+1,j)(r,t)],
 eta_N^2=N^-gamma.
```
It is odd under site reflection in tau and lower bond midpoint reflection in s (each exchanges the two determinant terms), and even under both unused site reflections. It is truly one-slice in r or t and has fixed thickness in the odd directions. Its mean is zero by the independent spin flips of the planes. Two terms with distinct unordered pairs of plane labels are orthogonal: some plane appears to power one and its spin-flip expectation vanishes. For N>=8 the two distinct pairs in Y at one anchor cannot match either pair at a different (tau,s) anchor (a swap of the i-1,i+1 pair would require 4=0 mod N; the j,j+1 pair identifies j). On the same anchor the two diagonal terms match themselves and the crossed terms vanish. Thus with c_N(h)=E_Ising[sigma(0) sigma(h)] one has the exact covariance
```
 C_Y(h_tau,h_s,h_r,h_t) =
     2 eta_N^2 1_(h_tau=h_s=0) c_N(h_r,h_t)^2.                  (4)
```
In particular all odd-axis separated coefficients vanish, satisfying the required nonpositive sign, and the true unused-axis separated covariance has positive transfer weights for every other normalized Fourier label. The law's orientation family preserves the specified parity and can be mapped to the rotated source family by coordinate permutations, rather than requiring a scalar under axis swaps.

An elementary global bound shows c_N(h)^2 is close to one uniformly. A connected plane has 2N^2 undirected edges. A spin assignment's set of disagreeing edges determines it up to global flip. Each nonempty disagreement set of size k contributes weight at most 2 exp[J(2N^2-2k)]; the constant configurations alone have weight 2 exp[J 2N^2]. With d=e^-2J=N^-8,
```
 P(nonconstant plane) <= (1+d)^(2N^2)-1 <= 4 N^-6
```
for N large, using exp(x)-1<=2x at x=2N^-6<=1. Thus c_N(h)>=1-8N^-6, |1-c_N(h)^2|<=16N^-6. This counting uses no Peierls limit, no graph constraint omission as a lower bound, and works at fixed finite N with strict positive weights.

The exact full four-frequency covariance of (4) is independent of u,p_s and
```
 C_hat_Y(u,p_s,v_r,v_t) =
 2 eta_N^2 [N^2 1_(v_r=v_t=0)+ E_N(v_r,v_t)],
 |E_N(v_r,v_t)| <= 16 N^-4.
```
It is nonnegative on the whole grid as a classical covariance. At any nonzero r or t bin it is O(eta_N^2 N^-4), stronger than the R126 hard-node bound. For windows including zero, H_Y(u,W) is bounded above and below by constants times w_s eta_N^2, up to O(eta_N^2 N^-4 w_s w_r w_t). Thus it realizes the partial R126 exponent 1+gamma at W~1/N, but not the target 3 even up to any fixed poly(beta), since gamma<2. Its plane block self is at least c b^2 eta_N^2 by (4), so the new concrete supplier fails in precisely that comparator. For a strictly positive-definite transfer on every axis (rather than rank-one on the two independent directions), add ordinary nearest-neighbor ferromagnetic couplings J'=N^-20 along tau,s to each species, keeping J=beta along r,t. This preserves translation, reflections and the permuted-species hypercubic law. Every axis now has D K D with its own K tensor of a strictly positive two-spin matrix. The log weight perturbation is at most 2N^4 J' per species, so the normalized one-species density ratio is between exp(-4N^4 J') and exp(4N^4 J') (for the joint six-species law use 24 instead of 4), giving TV O(N^-16) in either case. Y still has zero mean by each exact odd reflection; its bounded pair covariance changes uniformly by O(eta_N^2 N^-16), and every Fourier coefficient by O(eta_N^2 N^-12). Thus the same two displayed asymptotic budgets and the low-gap ratio below hold with the same leading exponents. Although (4) is then approximate, the separated odd-axis sign is exact: the reflected fixed slab insertion is minus its adjoint, so both disjoint thermal arcs give a nonpositive self reading. All unused-axis positive one-slice transfer differences remain exact. This regularization removes reliance on a noninjective transfer. All models here remain distinct from Wilson–Majorana.

One can additionally locate the unrecovered comparator weight in the actual unused-axis transfer, not merely assert it is static. For p_t=0, r-transfer at zero has C(0)-C(pi) >= c eta_N^2 N^2; at v=2pi/N its positive difference C(v)-C(pi) <= C eta_N^2 N^-4. In the R126 exact positive kernel for q<1 the ratio to its zero-bin kernel is
```
 K_N(q,X)/K_N(q,0)=(4-X)/4 * (1-q)^2/((1-q)^2+q X).
```
For 1-q>=N^-3 and X=z(2pi/N)<=4pi^2/N^2 this ratio is >=c N^-4 (q=0 included); q=1 is below threshold and the tie is retained. Therefore the fraction of DC weight with 1-q>=N^-3 is O(N^-2); the actual finite positive transfer measure carries almost all large signal on smaller gaps or ties. This is a concrete countermodel to abstract momentum-dispersion conclusions obtained by simply composing two axis tests, not a refutation of the actual Wilson source or angular gate.

## 4. Scope and verification

Plane127.lean proves the finite two-envelope averaging, normalized block price, pair-count Fourier budget and low-gap ratio/lower-bound algebra under their stated hypotheses. verify_plane127.py separately checks exact finite determinant parities, pair coincidence and covariance with nontrivial periodic 2D Ising planes, transfer factorization/eigenvalue signs, finite Fourier/Parseval block price and rational low-gap ratio/counting guards. Native Lean 4.36/mathlib strict replay passed ten finite declarations (only propext, Classical.choice, Quot.sound). The isolated exact Python replay passed 1128 determinant pair/parity checks, 327 exact nontrivial 2D transfer/Walsh checks, four 2D Parseval checks, 864 disagreement tail guards, 90 ultralow gap ratio guards, 6040 envelope checks. Mathematical proofs for the actual transfer, polynomial source bounds and comparator's asymptotic rate are not an end-to-end Lean formalization. No G, score, credit, scalar physical band or tuned/volume/graded hierarchy result. The next genuine task is to control the actual normalized local plane source by source-specific Wilson geometry; generic double-odd RP and fixed-degree locality alone cannot do this.
