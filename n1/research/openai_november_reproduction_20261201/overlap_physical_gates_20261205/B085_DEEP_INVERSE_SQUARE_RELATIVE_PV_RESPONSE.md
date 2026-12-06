# Same-normalizer deep inverse-square contrast by relative PV response

Work at a finite cutoff and ε>0 with the actual anchored probability \(\mathbb P_\epsilon\) used for the specified source channel, and \(B=M_\epsilon^\dagger M_\epsilon\) for the literal \(M_\epsilon=D+W+\epsilon I\). No fields, orientation, anchor, source/contact choice, or denominator are changed. This is an exact auxiliary spectral response at each actual gauge field, not a claim that the original Ward operator is a spectral derivative. Normalize all traces by V after taking the original expectation.

Let \(x=r^2\), \(Q=x(B+xI)^{-1}\), and \(G_{k,x}=B^{-1}Q^k\), \(k\ge2\), with \(r\) of order the finite-size threshold \(1/b\). For the spectral low count \(\sigma\le r\) one has
\[
 \mathbf1_{(0,r]}(|M_\epsilon|)|M_\epsilon|^{-2}
 \preceq 2^kG_{k,x},\qquad
 G_{k,x}\preceq B^{-1}\mathbf1_{(0,r]}(|M_\epsilon|)
       + B^{-1}Q^k\mathbf1_{(r,\infty)}(|M_\epsilon|).
\]
This smooth positive contrast therefore detects exactly the remaining inverse-square supplier once the high branch is paid. In detail, assume the original-law annealed \(e(u)=V^{-1}\mathbb E_\epsilon n(u)\lesssim u^4\) on \(r\le u\le s\), as sought from the genuine signed curvature criterion. For \(r<\sigma\le s\), dyadic decomposition gives
\[
 V^{-1}\mathbb E_\epsilon\operatorname{Tr}[G_{k,x}\mathbf1_{r<\sigma\le s}]
 \le C_k r^2
 \sum_{j\ge0}2^{-(2k-2)j}\lesssim_k r^2 .
\]
For the last truncated bin the estimate uses \(e(s)\lesssim s^4\), with upper endpoint within factor two of its lower end. Above \(s\), bounded total dimension per site gives \(C r^{2k}s^{-2k-2}\), with no unproved hard Weyl assumption. Thus for \(r\asymp N^{-1}\) and \(s\asymp\beta^{-1}\), \(k=2\) makes all filter leakage \(O(r^2+r^4s^{-6})=O(r^2)\) eventually along \(\beta=4\log N\).

An exact single-family response realizes the filter. At fixed B let
\[
 A(z,t)=\tfrac14\operatorname{Tr}\log[I+t(B+zI)^{-1}],\qquad
 L_k(t)=A(0,t)-\sum_{j=0}^{k-1}\frac{(-x)^j}{j!}\partial_z^j A(x,t).
\]
For \(t\ge0\), this is the genuine positive confluent Taylor remainder in the spectral regulator \(z\), exactly
\[
 L_k(t)=\tfrac14\int_0^t\operatorname{Tr}\big[(B+yI)^{-1}
      (x(B+(x+y)I)^{-1})^k\big]\,dy .
\]
To see this, \(\partial_t A(z,t)=\frac14\operatorname{Tr}(B+(z+t)I)^{-1}\) and its derivatives in \(z\) give the geometric resolvent series. Its finite remainder at \(z=0\) is precisely the integrand. In particular \(4L_k'(0)=\operatorname{Tr}G_{k,x}\). In the actual anchored expectation the response uses precisely the same denominator at all (z,t); if \(B=(\gamma_5M_\epsilon)^2\) by verified \(\gamma_5\)-Hermiticity and the twist preserves Majorana skewness, \(A(0,t)\) can instead be read as the logarithm of the modulus ratio of actual Pfaffians at the pseudoscalar source \(i\sqrt t\,\gamma_5\). Neither of those extra properties is assumed for the normal-square identity or claimed for unspecified W.

There is even a finite-step zero-safe criterion with no infinitesimal differentiation. Accretivity of the literal operator gives \(B\succeq\epsilon^2I\). If \(0<t\le\epsilon^2\), each integrand eigenvalue divided by its y=0 value is
\[
 \frac{\lambda}{\lambda+y}
 \left(\frac{\lambda+x}{\lambda+x+y}\right)^k\in[2^{-k-1},1].
\]
Consequently \(4\mathbb E_\epsilon L_k(t)/(Vt)\) is sandwiched between \(2^{-k-1}\) and 1 times the original inverse-square filtered trace expectation. A uniform \(O(s^2)\) bound on this nonnegative same-normalizer finite-difference response at \(t=\epsilon^2\) suffices for the original deep pin pressure. Conversely the original inverse-square supplier and the intermediate same-law Weyl bound imply that response bound, up to the hard leakage above. This is a positive quantitative alternative target, not a proof of the required uniform response; evaluating it requires the original field measure and the actual oriented anchor. In particular no uniform bound follows from a finite t independent of ε, where a near-zero singular eigenvalue has arbitrarily bad derivative-to-secant ratio. The unshifted original mass/anchor differential and other Ward terms are not replaced.

The companion verifier evaluates 32,102 exact rational scalar filter, derivative, finite-regulator, and sharp single-doublet secant checks. These are algebra checks, not estimates over physical gauge histories.

## Independent finite tilt under comparable doublet pairing

There is a precise regime in which the fixed-t obstruction disappears. Suppose the actual deep squared singular slots occur as Kramers doublets and can be paired into disjoint pairs of doublets with squared-singular ratio at most K≥1; a partner just above r is allowed. Restrict this assumption to the pairs needed to cover the desired deep slots, and keep any unpaired slots as a separate positive trace. Put \(a=g(\lambda_1), b=g(\lambda_2)\) with \(g(\lambda)=\lambda^{-1}(x/(\lambda+x))^k\). Their ratio is at most \(L=K^{k+1}\). The genuine rooted normal-square uplift is
\[
 U(t)=\det(I+tG_{k,x})^{1/4},\qquad
 U_{\rm pair}(t)=\sqrt{(1+ta)(1+tb)}
 \ge 1+t\sqrt{ab}\ge1+t\frac{\sqrt L}{1+L}(a+b).
\]
The first inequality is just \(a+b\ge2\sqrt{ab}\). Multiplying these nonnegative factors and dropping factors on unpaired slots gives
\[
 \frac{2(1+L)}{t\sqrt L}\mathbb E_\epsilon[U(t)-1]
 \ge \mathbb E_\epsilon\operatorname{Tr}(G_{k,x}\text{ on paired slots})
\]
(the trace counts both slots of each doublet). Thus one may use a finite t independent of ε if the pairing is proved uniformly and a finite tilted-partition ratio under the same original anchor is bounded. Even on mixed histories this is a global bound on the paired subtrace; do not change the denominator by conditioning on a good pairing event. If pairing fails, its remaining physical unpaired pressure must be estimated by the previous ε-scale response or another method.

One exact sufficient pairing hypothesis, where the actual \(H=\gamma_5M_\epsilon\) is Hermitian and has Kramers symmetry, is the presence of a unitary grading \(\Gamma\) with
\[
 -\eta |H|\preceq-\Gamma H\Gamma^\dagger-H\preceq\eta |H|,\qquad 0\le\eta<1.
\]
Indeed \(H\pm\eta |H|\) have identical sign/order strata and eigenvalues \((1\pm\eta)h\) for \(h>0\), \((1\mp\eta)h\) for \(h<0\). Ordered Weyl between these and \(-\Gamma H\Gamma^\dagger\), whose spectrum is the negative of H, pairs each positive eigenvalue with a comparable opposite negative; Kramers multiplicities then supply the doublet grouping. This can also be applied on a verified invariant subspace carrying the actual low spectrum (and partner spectrum). Chiral pairing of unshifted overlap is not evidence for this form inequality after the literal W contact is inserted. Neither a true uniform pairing nor a bound on the finite tilted-partition ratio is asserted here. The one-doublet example above explains why verifying such a pairing, or bounding genuinely unpaired pressure separately, matters.

The paired comparison and relative-form finite fixture add 12,916 exact checks (45,018 total).
