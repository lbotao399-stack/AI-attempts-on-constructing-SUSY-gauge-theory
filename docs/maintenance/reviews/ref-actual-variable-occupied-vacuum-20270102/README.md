# Actual terminal occupied small-box vacuum with fixed hard-two prefix and variable ordinary filters

Main 45ce40323324dbb3897467e97e394b13cbe824d3. Use actual special first fixed L0 (physical hard2 gauge, soft fermion), original Bands(2)–(5), ScheduleBands(1)–(6), packet151 actual selected denominator and packet153 common special-prefix variable order. This supplies the physical terminal free-range bound, with an extensive instead of log-side product lower bound, as well as exact same-law small-box application. The original paired state is massless bare physical, not auxiliary heat. No physical mass gap assumed. Actual full fitted unmarked hierarchy/terminal reference locality and scalar bounds remain required.

## 1. Fixed prefix separate from the increasing filter orders

On the microscopic MID spin lattice the original free graph over the plus space has vector v_b(q)=sin q/(omega(q)+k(q)), as in original Bands. It obeys |v_b(q)|<=C/|q| on the centered real cube away from its sole pole at q=0, with v_b(q)=2q/|q|²+O(|q|) near zero. Hard-two acts on gauge links, not on the fermion coordinate. The one actual first soft column of L0, m0=J0-1 boxes gives the exact graph of its output
```
v_*(q) = L0^{-1} sum_{r mod L0} h_{L0}((q+2pi r)/L0)^{2m0}
                                v_b((q+2pi r)/L0).
```
This is the original alias grouping of the two actual open ends in ScheduleBands(2), with no independent first fermion hard block. L0 and m0 are fixed. The principal term has the same residue 2q/|q|² since h_{L0}(0)=1 and it is even; all other finite aliases are regular at zero. Thus |v_*(q)|<=C_* /|q| on the real cube away from zero. The corresponding projection is the one fixed first stationary free projection P_* of the actual hard2+soft source.

For every later *ordinary* retained level s let M be the product of ordinary remaining ratios from s to the fixed-prefix output, and H_ord the product of their actual box filters evaluated at that inner scale. Repeated exact alias grouping yields
```
v_s(p)= M^{-1} sum_{r mod M} H_ord((p+2pi r)/M)^2 v_*((p+2pi r)/M).
```
The normalization is precisely 1/M, by the original L^-1/2 per leg and alias grouping, not 1/(2L0 M). At least one copy of each ordinary centered box is present. On real momenta every probability-box multiplier has modulus <=1, and the product of the one chosen copy along the ordinary ratios is h_M exactly. Hence |H_ord(q)|<=|h_M(q)|. This needs neither monotonicity across the special fixed prefix nor a negative power of any alias multiplier. Choose centered representatives of q_r in [-pi,pi]^4, retaining r so p+2pi r=M q_r. For each coordinate
```
 |sin(M q_r/2)/(M sin(q_r/2))| <= min(1, pi/|p_mu+2pi r_mu|)
                               <= C/(1+|r_mu|).
```
The removable zero limits are included. For r≠0 at least one |p_mu+2pi r_mu|>=pi. The principal term is bounded by C_*/|p|. Nonprincipal terms have M^{-1}|v_*(q_r)|<=C_*/pi and their total is bounded by C_* sum_{r in Z^4} prod_mu(1+|r_mu|)^(-2), finite, independently of M and of the number of ordinary steps. M=1 uses the fixed-prefix bound directly. It follows uniformly on the actual centered real coarse momentum cube that
```
 |v_s(p)|<=C/|p|,   p!=0.
```
This is a real bound only; full analytic strip/local derivatives of the curved bank require the actual original stationary/source bounds. No all-depth projection derivative or physical gap is inferred just from this real estimate.

## 2. All-AP actual terminal graph and determinant

At observing side n (even, admitted), momenta are the actual centered p_mu=(2k_mu+1)pi/n, so p!=0 and |p|>=pi/n. On the plus spin space the projection compression eigenvalue is d_s(p)=1/(1+|v_s(p)|²), as in original Bands. Color multiplicity is three, spin plus rank two, giving six coordinates per momentum. The flat projection from the actual occupied range F to the plus space has smallest singular value >=c/n.

More is true of the determinant and the sitewise inverse graph. For r>=pi/n, the count of momenta with ||p||_infty<=r is <=C(nr)^4 (count the four centered integer intervals). For dyadic shells 2^(-j-1)<||p||_infty<=2^-j, use this count; shells below the minimum are empty. Therefore
```
 (1/n^4) sum_p |p|^-2 <= C (1+sum_j 2^-2j),
 (1/n^4) sum_p log_+(1/|p|) <= C (1+sum_j (1+j) 2^-4j).
```
The modes outside the unit cube have bounded summands. The flat graph X=P_-F(P_+F)^-1 in the original canonical frame has Fourier norm |v_s(p)|; each **site column** and adjoint site column thus has norm at most a constant by the first bound. The paired reference wedge, with its actual orientation at the flat point, has plus overlap magnitude
```
 A_flat = product_p d_s(p)^3 >= exp(-C n^4).
```
Here the exponent 3 is the sqrt of the determinant over six occupied coordinates at each p. Indeed d_s(p)^(1/2)>=c min(1,|p|), and the second shell sum controls its log. This improves the weaker (c/n)^{6 n^4} bound, and does not use an inverse of the raw physical overlap/Pf. The plus reference graph may have operator norm O(n), which cannot be assigned to every exterior letter.

## 3. Actual weak terminal perturbed range

Use the original admitted stationary local reference projection H(U) (not original bare overlap unless the width is one). On the whole microscopic-independent terminal weak ball, all positive terminal gauge links have chord<=x^-1. The actual stationary localization supplier gives ||H(U)-H(1)||<=C/x and uniform absolute row/column sums; all repairs and flag predicates inactive there. This is the same complete actual reference for both compensated and fitted unmarked output. Let A=H(U)|_F and B=P_+ A, B0=P_+|_F. Rank equality follows from ||H(U)-H(1)||<1, and ||B-B0||<=delta=C/x. Thus ||B0^-1(B-B0)||<=C n/x, at most 1/2 on the actual small boxes n=O(b(x)) in the fixed scheme, and also n=O(b(x)^2) on a fixed stage of the common variable scheme after its own delay. Then B invertible, and
```
 |det B| >= |det B0| (1-C n/x)^{6 n^4} >= exp(-C' n^4).
```
The normalized transported occupied basis is the isometry A(A* A)^(-1/2) from F. Its plus determinant is at least |det B| because A*A<=I. This proves the same extensive lower on |A(U)| for the true normalized reference wedge, not its nonunitary transported basis. On the actual paired real frame choose its fixed orientation matching the flat positive overlap; continuity and nonzero overlap thus make the reference pairing positive on this weak ball.

Writing X(U)=P_- A B^-1, the inverse identity gives ||X(U)-X(1)||<=C n²/x. Thus every site and adjoint site column is uniformly bounded on this whole ball. When a unit exterior slot includes the actual H(U) or 1-H(U) projection, its coefficients have bounded absolute column sums, and the same bound holds after graph conjugation. The graph relation T=wedge(1+X(U)), X(U)^2=0, gives T Omega_+=Psi_H/A(U), with bra Omega_+ fixed by T. Conjugation changes a creation column by 1-X and a removal by 1+X*, with uniform **site** norm, not ||X|| per slot. Increase the actual fixed observing-level letter weight h above this constant before delay; on the variable schedule this is at one fixed observing stage, not a uniform h across all orders.

## 4. Physical same-law small-box compensated lower bound

Use the original actually fitted regular exponent/graph on this terminal weak ball, with total anchored regular absolute norm <=C w(x), stationary displacement C(U) zero at identity and absolute sum <=C n^4/x by the original local source. No original prescribed flagged K member survives. The original paired bra applied after exact triangular conjugation differs relatively from its reference pairing by at most exp[C n^4(w(x)+1/x)]-1 <=1/2 after the actual delay (n=O(b²), w<=C S_x/x, b=ceil(log x)^2). This is the original unscaled low-source full exponential estimate; requires actual fitted norm/derivative supplier, not an inferred pointwise nonnegativity of the individual gas terms.

The remaining real stationary/clipped scalar on this ball is bounded below exp(-M n^4) by the actual fitted scalar local absolute budget. Probability Haar mass per actual positive retained bond inside chord<=x^-1 is at least c x^-3 (local three-dimensional chart). The nonnegative scalar marginal after integrating tags is the original **massless** positive oriented Pf law transported by the actual normalized probability kernels, including the special deterministic hard2+one soft step. Fine physical cutoff in this argument can be the actual chosen plateau c=1 near identity (kappa_collar=0, bare zeta=beta); the entire physical cutoff must be retained elsewhere. No imported convolution c=f*f coefficient or second hard-noise determinant. Remove the actual scalar per history once, including the original bare physical scalar count 6(2n_N)^4 and the actual first quotient, Gram and soft noise normalizers. At level s this gives, in compensated units,
```
  D=e^(-u_s) Z_phys >= (1/2) exp[-(M+C')n^4] (c x^-3)^(4 n^4)
                     >= exp[-A_x n^4].
```
The lower is uniform in ultraviolet depth on these fixed initial/reference boxes; A_x may depend on the fixed observing x, actual order and delays. In particular the improved determinant cap is extensive without an extra log n. This is a positive integrated physical denominator; no division by the raw Pf on zero sectors. To pass it to selected large periods, use original exact same-law fixed-scheme period reindex and analytic deficit selection, and for the variable scheme the actual matched common bare law scalar comparison on the small intermediate box. The weak ball only supplies this necessary small-box lower; it does not by itself prove either the large-period same-scheme comparison, actual all-depth fitted source or stationarity/locality of a nonflat bank.
