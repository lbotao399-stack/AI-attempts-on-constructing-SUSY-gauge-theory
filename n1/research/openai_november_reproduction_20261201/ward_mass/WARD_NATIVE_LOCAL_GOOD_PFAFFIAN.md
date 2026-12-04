# Local Chebyshev reconstruction of the native good-Pfaffian prefactor

Input draft #268 at 13eba1d43aaf41c6e8e30bdcab71d757830071e5 and the [coercive native box chart](WARD_NATIVE_COERCIVE_BOX_CHART.md). Keep the original oriented charge-compatible Wilson–Majorana operator, physical AP seam and source expansion. The following removes a volume-wide good-block determinant computation from the retained-mode chart; it does not compute the retained Schur Pfaffian or infer the physical Ward sign.

## An absolutely oriented path from tiny blocks

Fix the good subspace \(\mathcal G\) in the original tree frames, including both good-box and dimer fallback cases, and keep this basis fixed. At every edge connecting different boxes multiply the forward and backward hopping coefficients by \(s\in[0,1]\), **retaining** their endpoint terms in the diagonal of \(W\); leave all internal hops unchanged. This includes the actual AP closing edge with its original sign. For a crossing edge \(x y\), its Wilson form becomes
\[
 \tfrac{s}{2}\|u_x-U_{xy}u_y\|^2+\tfrac{1-s}{2}(\|u_x\|^2+\|u_y\|^2)\ \ge0.
\]
The internal box estimates are untouched, \(\mathcal K_s\) is still skew adjoint, and \(A(s)=C_{\mathcal G}P_{\mathcal G}D_m(s)P_{\mathcal G}\) is skew, with \(s_{\min}\ge a=1/4\) at heavy \(m=-1/2\) and \(\|A(s)\|\le B=13\). The last bound follows from the diagonal mass/Wilson terms and at most 4 covariant shift pairs, or convexity between \(s=0,1\) and the uniform donor bound (the block projection of the full operator at zero is a pinching). The \(\gamma_5\)-Hermitian accretive path fixes the good Pfaffian phase relative to \(C_{\mathcal G}\), so the actual ratio \(\operatorname{Pf} A(1)/\operatorname{Pf} A(0)\) is positive. At \(s=0\) the good block is a direct sum of boxes of at most 16 site fibers, hence its oriented Pfaffian is the signed reordered product of small original box Pfaffians. In a fixed chart this gives
\[
 \log\frac{\operatorname{Pf}A(1)}{\operatorname{Pf}A(0)}
 =\tfrac12\operatorname{Re}\int_0^1\operatorname{tr}[A(s)^{-1} E]\,ds,\qquad E=A(1)-A(0).
\]
There is no Pfaffian orientation claim about the full reference \(M_0\), and no crossing along this auxiliary path needs to be interpreted as a physical background.

## A local polynomial with multiplicative accuracy

For any skew good block with this certified interval use \(H=A^\dagger A\),
\[
 R_k(x)=\frac{T_k((B^2+a^2-2x)/(B^2-a^2))}{T_k((B^2+a^2)/(B^2-a^2))},\qquad
 L_k(A)=\frac{1-R_k(H)}{H}A^\dagger .
\]
The quotient is a polynomial since \(R_k(0)=1\); there is no solve in its application. With \(\rho=(B-a)/(B+a)\in(0,1)\), the exact Chebyshev formula gives \(\max_{[a^2,B^2]}|R_k|\le2\rho^k\). Therefore \(\|A^{-1}-L_k(A)\|\le2\rho^k/a\), with \(L_k\) of propagation at most \(2k-1\) on the original periodic nearest-box graph. Using \(L_k(A(s))\) in the oriented trace integral gives a log-ratio error at most
\[
 \frac{\rho^k}{a}\sum_e\operatorname{rank}(E_e)\|E_e\|,\qquad E=\sum_{e\,\mathrm{crossing}}E_e .
\]
Use the rank bound on the endpoints of each original edge after good projection; charge and sources stay in their actual basis. This uses the trace duality estimate \(|\operatorname{tr}(UV)|\le\|U\|\operatorname{rank}(V)\|V\|\), not a pointwise sign assumption on a hopping term. The sum is \(O(N^4)\) with fixed fiber, so \(k=O(\log(N^4/\varepsilon))\) suffices for a certified multiplicative factor \([e^{-\varepsilon},e^{\varepsilon}]\) in the good amplitude. The integral of the replacement is an exact polynomial integral of degree at most \(2k-1\) in \(s\); recover it by \(2k\) distinct rational-node evaluations and exact polynomial quadrature, or enclose each reality-preserving algebraic coefficient. Thus no separate numerical integration discretization is assumed. On a torus each ball of \(R\) box steps has \(O((1+R)^4)\) boxes, uniformly through wrapping. For each fixed edge and quadrature node, at most fixed-many basis columns in a radius \(2k\) ball and \(O(k)\) sparse recurrences suffice. Consequently the trace update costs \(O(N^4 k^6)\) arithmetic operations at fixed spin/color rank (excluding exact input bit complexity and any conditioning in interval evaluation). The result is about uniform controllable relative accuracy and locality, not a claim that crude constants make it faster at \(N=36\).

## Physical pair cylinders and interaction of separated changes

For the usual parallel temporal pair of direction-\(\mu\) spatial links, choose the spatial pairing endpoints along \(\mu\) so their common longitudinal link crosses distinct boxes; do not wrap any box at the physical AP seam. This can be done with intervals of length one or two by using singletons if needed. Thus arbitrary pair quaternion values leave every internal-box reference test and each fallback dimer unchanged. In this common chart \(A\) and every affine interpolation in the pair updates preserve the certified bounds and the real orientation ratio. For a perturbation \(E_S\) supported in box union \(S\), calculate its good log-Pf ratio instead on the principal box compression to the radius \(2k\) ball about \(S\); all full diagonal terms are retained. That compression inherits accretivity, and the two versions of \(L_k\) have identical \(S\)-to-\(S\) blocks by walk support. Consequently
\[
 \left|\log\frac{\operatorname{Pf} (A+E_S)}{\operatorname{Pf} A}-
 \log\frac{\operatorname{Pf} (A_{\rm ball}+(E_S)_{\rm ball})}{\operatorname{Pf} A_{\rm ball}}\right|
 \le \frac{2\rho^k}{a}\operatorname{rank}(E_S)\|E_S\|.
\]
The same inequality also holds for general affine local updates if all intervening good blocks are independently certified with this floor and orientation. If two changes \(E_S,E_T\) are separated farther than \(2k-1\) box steps and the rectangle \(A+tE_S+uE_T\) retains the bounds, then the two-crossing mixed derivative
\[
 \partial_t\partial_u\log|\operatorname{Pf}A(t,u)|=-\tfrac12\operatorname{Re}\operatorname{tr}(A(t,u)^{-1}E_S A(t,u)^{-1} E_T)
\]
is bounded by \(2a^{-2}\rho^{2k}\min(\operatorname{rank}E_S,\operatorname{rank}E_T)\|E_S\|\|E_T\|\). Both cross blocks of the inverse are compared to the exactly vanishing cross blocks of \(L_k\). Integrating proves the same bound for the mixed log difference. This estimate is in the original fixed exterior and applies to the good reference prefactor only. A retained sector with tiny eigenvalues, an orientation cancellation in a signed Schur Pfaffian, or the source-dependent marked weight still requires the exact retained-mode treatment and the true exterior integration. No conclusion follows for the integrated signed observable merely from localizing this positive good prefactor.

The same polynomial gives a matrix-free retained Schur approximation. If \(J\) is the original good-to-retained coupling (without the separately carried source legs), then \(\|J^\top(A^{-1}-L_k)J\|\le 2\rho^k\|J\|^2/a\), independent of the number of retained modes. Since the coupling has one box step and \(\|J\|\le B\), the approximate retained operator has range at most \(2k+1\). If an exactly skew approximation is desired, antisymmetrize its coupling correction by \((X-X^\top)/2\); the same error bound holds relative to the exactly skew correction without enlarging range. This gives a genuine sparse multilevel input, but has no relative retained Pfaffian accuracy without a certified spectral or singular-value margin.

[Exact finite oriented path, propagation and quadrature replay](check_ward_native_local_good_pfaffian.mjs).
