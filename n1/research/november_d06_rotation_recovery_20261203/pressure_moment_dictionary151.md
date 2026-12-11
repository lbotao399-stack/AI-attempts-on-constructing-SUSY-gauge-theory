# R151: actual two-scale conditional pressure moment dictionary for the physically priced scalar angular test

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, human Renko6626, native Dot root. Input 85573c80a43b3cd44bc8fcf21a8b2206d5e47b18, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex. Same original strict real homogeneous inner-subpole mass, beta=4 log N, equal all-AP torus with a=P/N, fixed guarded P or P~sqrt N. This is a physical-price reduction of the actual retained **scalar** pressure, not proof of typical mixing, unmarked stress smallness, a tuned mass, D10 or D06 completion.

Source pins: R88 actual_point_to_set_entropy.md 1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4 §5; R134 clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4, collective134.md 97ad7d945335f44be0571344c4142ff9559f9e96; R96 actual_variance_endpoint.md fe2de8ad9142b770af4af3c92f6054351554e8e0; R61 near_angular_window.md 42dd68ec970da91dcce4d638c9515416465b43cd §1; R150 marked_angular_flux150.md 8c78149b5bbf8e5ce6f5f93d73200871c4cb854d §4; marked_boundary_cross150.md 511f5cb87c7653d460154547170c112f4163b6b6. These are all the actual same-law scalar source estimates. The new step is local **higher-moment compression at a second, strictly larger mesoscopic scale than the separator** at full physical price, not fitting local scalar data to a proxy with a new normalization.

## 1. Exact actual coarse-separator prediction; physical innovation already paid

Let V=N^4, f_x be the individually centered R134 action mass mark of the actual smooth positive law mu_c, omitting the irrelevant overall sign of the source. It is bounded O(1) everywhere, of complete read radius R=O(beta^2 log beta), including the full trace contact convention. Its centered covariance matrix C equals the translation-invariant kernel C_m(y-x). The R96 operator price 0<=C<=M_m I holds with M_m<=C beta^(1/3) on the common selected mass, or E_m M_m<=C beta^(1/3) if separately centering and then averaging. No law conditioned on a signed Pfaffian occurs.

For a fixed signed angular test psi, the actual physical scalar difference, up to the original paid source/contact and cubature errors, is
  A(psi)= (a^-2/V) E[f^T K f], K_xy=psi(a(y-x)).
Use a guarded (periodically extended) fixed smooth physical test and its proper-hypercubic average. psi and all jets of order <=3 vanish at the origin (R150 §4; odd jets killed by -I and the averaged second jet is proportional to the rotation-invariant trace). One may symmetrize psi by h->-h without changing this pairing. The chart is chosen with fixed physical compact support; no assertion about full rotations of the torus.

Put b=floor(a^-1/2 beta^(-1/12-eta)), fixed eta>0. Partition every periodic direction into intervals of integer sizes in [b,2b] up to fixed rounding constants; all cells have diameter <=C b. Hold the **actual** common separator S of stored base-link strips of thickness C R around these cuts, C large enough that no finite-read factor of the smooth log-polynomial measure intersects two free interiors. The entire conditional Gibbs law given S factorizes across free interiors. Each f_x's full read may involve more than one interior if its anchor is near a cut; this does NOT require f_x itself to split additively. If d_inf(x,y)>C b, their sets of interiors are disjoint, hence conditional covariance is zero by this conditional product. The same holds if f_x is S-measurable. Define t=E[f|S], e=f-t. Total covariance gives
  C=P_S+T_S, P_S=E[ee^T]=E Cov(f|S), T_S=E[tt^T],
  0<=P_S,T_S<=C<=M_m I.
For EACH deterministic S layout (or the average over its translations), the contribution of P_S is physically paid: average P_S over all translations, then tr(K P_S) is unchanged because K commutes with them, while the averaged matrix remains PSD, <=M_m I and supported in d_inf(h)<=C b. Pair its translational kernel with chi(h/b) psi(ah), where the fixed radial chi equals 1 on that support (enlarge the radius by a fixed factor). R61's compact Fourier l1 bound, using zero jets through order 3, is C_psi (a b)^4. Consequently
  |a^-2 tr(K P_S)/V| <= C_psi a^2 b^4 M_m = O(beta^(-4eta)).
All original contact and anchor cubature errors from R150 are separately paid. Thus after averaging over the held-link values of this fixed layout the innovation is eliminated, not simply assumed fast; this is not a quenched statement on each exterior realization, and there is no need to pay it again as long-time stress.

## 2. Second scale, higher polynomial moments and no aliasing assumption

Fix any 0<delta<1/2 and an integer d>=0 with delta(d+1)>2. Use a SECOND deterministic periodic rectangle partition into macro-cells E of integer side lengths comparable to L=floor(a^(-1+delta)), so L/b->infinity, a L->0, L<N/4 eventually. These macro-cells need not align with the separator. In each cell let U_E be the real subspace of all sampled polynomials of total degree <=d in its unwrapped centered coordinates (rescaling by L does not change the span). Pick an orthonormal real basis w_{E,j}, extend it by zero outside E. There are at most D=binomial(4+d,4) per cell, no ill-conditioned monomial inversion is assumed. Let Q be the orthogonal projector on the direct sum. Constant polynomial included. All deterministic macroprofiles are now source directions of the actual pressure, not an interpolation of gauge links.

Let e_k(x)=V^-1/2 exp(2 pi i k.x/N) with shortest-index representative k in [-N/2,N/2)^4, p_k=2 pi k/P. On each macro-cell Taylor expansion of exp(i a p_k . (x-center)) through degree d is a complex polynomial in U_E+iU_E. The real-axis Taylor remainder is bounded by |a p_k . (x-center)|^(d+1)/(d+1)! since all derivatives of exp(i s) have modulus one. Orthogonal best approximation and summing cell sizes therefore give
  ||(I-Q)e_k||_2 <= C_d min(1,(a L |p_k|)^(d+1)).
This is valid for seam-crossing cells as well, with unwrapped coordinates obtained by a periodic shift; e_k is exactly periodic.

Write K=sum_k lambda_k e_k e_k*, lambda_k=sum_h psi(ah) exp(2 pi i k.h/N) up to the harmless sign convention. For the fixed smooth physical test, Poisson summation gives a uniform bound for every fixed integer s>=0,
  V^-1 sum_k |lambda_k| (1+|p_k|)^s <= C_(psi,s,Pmin).
Indeed lambda_k=a^-4 sum_j psi_hat(p_k+2 pi j/a), with continuous Fourier convention psi_hat(p)=integral psi(z) exp(i p.z) dz. Since p_k is a shortest-coordinate representative, |p_k|<=|p_k+2 pi j/a|. After dividing by V, the RHS is bounded by P^-4 sum_{n in Z^4} |psi_hat(2 pi n/P)|(1+|2 pi n/P|)^s, uniformly bounded for P>=Pmin>0 by Schwartz decay and shell counting. This also proves the needed uniformity when P grows.

For each k and **any PSD T<=M_m I**, not necessarily translation invariant,
  |e_k* T e_k - (Qe_k)* T (Qe_k)|
     <= M_m ||(I-Q)e_k|| (||e_k||+||Qe_k||)
     <= 2 M_m ||(I-Q)e_k||.
This follows by two bilinear terms, not by incorrectly treating the cross terms as zero. Apply T=T_S and sum with the absolute lambda weights:
  |a^-2 tr(K (T_S-Q T_S Q))/V|
       <= C_(psi,d) M_m a^-2 (a L)^(d+1).
With delta=1/4 and d=11, this error is O(a M_m) and L~a^-3/4, while b~a^-1/2 polylog. D=binomial(15,4)=1365 is independent of N. On fixed P the number of macro-cells is O(V/L^4)=O(a^-1), not O(a^-2 beta^(1/3+4eta)) separator cells and not V. Any fixed delta>0 below 1/2 is available with correspondingly larger fixed d. The separate independent review develops a stronger squared projection error upon randomizing the separator layout. No assertion that fewer moments empirically suffice. The error bound is for the actual engineering a^-2 price; lower-order averaging does not automatically have this property.

## 3. Exact conditional-pressure coefficients and remaining supplier

Let Z_S(h;s) be the original compact conditional partition of all free coordinates given S=s and with literal affine onsite profile h included in F_c(D+P_h); omit independent pure exterior factors only if h-independent. Each coefficient
  A_(E,j)(s)=sum_x w_(E,j)(x) t_x(s)
is, up to the sign convention and the deterministic individual-mass centering, exactly the derivative at u=0 of log Z_S(u w_(E,j);s). Smoothness/compactness and complete same-law source derivative guarantee this, even for profiles straddling the fixed separator or several free cells. The partition need not factorize for the tilted law; the derivative is evaluated at the actual base conditional law. We keep any pure-held factor depending on h. All coefficients have mean zero. Put
  kappa_(E,j),(E',j')=w_(E,j)^T K w_(E',j').
Then Qt=sum_(E,j) w_(E,j) A_(E,j), so
  A(psi) = (a^-2/V) sum_(E,j),(E',j') kappa_(E,j),(E',j') E[A_(E,j) A_(E',j')]
     + O_psi(beta^(-4eta)+a^(-2) M_m (a L)^(d+1) + a^2 poly(beta)) + sp.
The covariance of the actual dictionary is compressed from T_S and therefore <=M_m I, with no assumption that macros are independent. Source angle coefficients kappa are computed using the actual fine grid (not by identifying a rotated integer cell). If desired choose psi already hypercubic averaged; for any fixed original compact physical rotation difference those averages preserve the pairing.

All analytic prices above are linear in M_m, so the same bound holds for the normalized average of separately centered mass kernels, with E_m M_m and per-mass pressure coefficients. No covariance of a mass mixture; no contact terms silently turned into product of conditional means beyond R150's proved separated two-mass representation. Using the untouched source error from R150, the remainder vanishes on both calendars. **Exactly the residual signed quadratic form of conditional partition gradients in (3), not their pointwise magnitude, is the outstanding scalar H3 supplier.** It is a bounded-polynomial local-profile family (at the second mesoscopic scale) and a single actual separator filtration. The result removes all fine-label angular test degrees of freedom up to controlled physical error; it does not pay retained coarse correlations. No unmarked E14, source mixing, Spin(4) full hierarchy or D10 claim.

Finite Lean/Python checks concern total covariance algebra, projector cross-term price and scale exponent, not Haar conditioning, Fourier decay or continuum.
