# Inner shell Hellinger: positive PV return and an actual conditional 1/beta gain

This is a separate inside-to-inside strategy from the finite-difference Pf cofactor identity. It uses true differential contacts but never a uniform massless inverse. Let \(M=D+W\) in original conventions, \(V=\dot M=\dot D+\dot W\) for an actual one-link tangent, and initially replace M by \(M_\epsilon=M+\epsilon I\), \(\epsilon>0\). Here and below only this section suppresses subscript epsilon. Put
\[
 B=M^\dagger M,\quad B_\delta=(M+\delta I)^\dagger(M+\delta I),\quad
 T=M(M+\delta I)^{-1},\quad K=B^{-1}-B_\delta^{-1}.
\]
Because \(B_\delta=B+2\delta\operatorname{Re}M+\delta^2I\), \(K\succeq0\). The output defect \(H=MKM^\dagger=I-TT^\dagger\succeq0\) is a contraction and is defined on the exact epsilon-zero branch without any inverse other than the hard one. The positive source-mass PV residual is \(r_\epsilon=(\det B/\det B_\delta)^{1/4}\), with the oriented original Pfaffian ratio agreeing. Its exact differential identity is
\[
 \partial\log r_\epsilon=\tfrac12\Re\operatorname{Tr}\big[K M^\dagger V-\delta B_\delta^{-1}V\big].
\]
Indeed \(dB=M^\dagger V+V^\dagger M\), whereas \(dB_\delta=dB+\delta(V+V^\dagger)\). Keep the explicit hard contact and its sign; a bound by the triangle inequality is not a claim this contact cancels.

For any literal local pin term \(V=X E Y\), with X a column map from pin space and Y a row map to it, native Hilbert--Schmidt Cauchy--Schwarz yields
\[
 |\operatorname{Tr}K M^\dagger XEY|^2
 \le\|E\|^2\operatorname{Tr}(Y K Y^\dagger)\operatorname{Tr}(X^\dagger H X).
\]
Use the factors \(Y K^{1/2}\) and \(K^{1/2}M^\dagger X\). Thus the true source derivative sees two *positive* anchored weights, the difference of the two inverse-square denominators and the output PV defect, not an unmarked inverse norm. In an actual sign derivative \(V=-\gamma_5(2\pi)^{-1}\int R_t(d\mathcal H)R_t\,dt+dW\), use pin X=\(\gamma_5 R_t P_\ell\), Y=\(P_\ell R_t\), E=\(P_\ell d\mathcal H P_\ell\), with the indicated scalar factor and separately the literal \(dW\) pin. The hard contact is estimated using its explicit \(B_\delta^{-1}\) trace or kept signed. The squared square-root derivative is exactly \(r_\epsilon|\Re\operatorname{Tr}[KM^\dagger V-\delta B_\delta^{-1}V]|^2/16\); for an anchor \(a=\|J_-\|_{\rm HS}^2\) use the true \(|\partial\sqrt a|\le\|\partial J_-\|_{\rm HS}\) almost everywhere and the product rule for \(\sqrt{ar_\epsilon}\). The formulas are also valid for nonnormal W-anchored M. High modes do not have to be compared by a power of form order.

## Conditional link Poincaré on a local strict collar

Consider an exterior for which the conditional one-link inside region K is an intersection of its local strict plaquette angle caps (fixed common radius \(0<a<\pi/2\)) and, optionally, the original extensive Wilson action cap. No claim for additional nonconvex restrictions. Write each target as a unit quaternion \(s_j\); allowed link \(U\) obeys \(s_j\cdot U>\cos a\). If K is nonempty, the staple vector \(S=\sum_j s_j\) has \(|S|\ge q\cos a\), and its direction c satisfies \(c\cdot U\ge\cos a\) throughout K. The extensive action cap restricts \(c\cdot U\) by an additional lower bound; it is either redundant or a convex spherical cap in this hemisphere. Hence K is geodesically convex. The conditional Wilson potential is \(-\kappa c\cdot U\), \(\kappa=\beta |S|\), with \(\operatorname{Ric}_{S^3}=2g\) and Hessian \(\kappa(c\cdot U)g\). It has weighted Ricci curvature ≥\(2+\kappa\cos a\gtrsim1+\beta\) on K. Weighted Bochner with Neumann conditions on each smooth convex approximation yields the spectral gap at least this bound: for mean-zero Neumann eigenfunctions, integrate the Bochner identity, retaining nonnegative squared Hessian and convex-boundary contributions. Smooth interior approx for cap intersections is obtained with softmax of their strictly geodesically convex defining functions in the common hemisphere, then passage in the variance/energy integrals; empty or zero volume fibers contribute zero. If the proxy also has local absorbed density ratio of log oscillation B_0, comparison of variances (by their infimum over centers) and energies transfers Poincaré with factor at most \(e^{2B_0}\); smooth for the compared reference is not required.

For q the possibly absorbed one-link conditional reference on the whole link, and both endpoints inside K, exact stationarity on conditional independent heat-bath replicas gives
\[
 \frac12\mathbb E_{q\otimes q}\!\left[1_{K\times K}
         (f(U)-f(U'))^2\right]
 =q(K)^2\operatorname{Var}_{q|K}f
 \le \frac{C}{1+\beta}\int_K |\nabla f|^2\,dq .
\]
The dropped factor q(K)≤1 costs only favorably. This is an actual thermal averaging gain, not an unjustified interpolation along gauge geodesics. Apply to \(f_\epsilon=\sqrt{ar_\epsilon}\) (same exterior), then take \(\epsilon\downarrow0\) on the **left** by dominated convergence (the ratio stays in [0,1], and true anchor bounded at each finite lattice). The right is bounded by the liminf of the *integrated regularized differential pressures* if those are controlled uniformly; pointwise Fatou alone does not give an upper estimate from their pointwise limit. When replacing exact positive regularized hard factor by admitted uniform log approximation, the two-endpoint tiny error is handled separately, not differentiated.

Thus, on the scoped genuine convex link fibers, an original normalized conditional differential pressure \(O((\log N)^{-2})\) at the physical running scale suffices for inside-to-inside Hellinger \(O((\log N)^{-3})\). The actual two-positive-defect and anchor supplier at this scale remains unproved. Do not assert this if the chosen physical shell also includes nonconvex spectral/topological/marked conditions without an additional restriction argument. Shell-crossing cost still uses its own prior pressure.
