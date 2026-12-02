# Typical retained gauge: transferring the gauge Hessian across angular sign restoration

Let the incoming history include the original fine Wilson–Majorana measure, all earlier native tag/noise draws and the full retained-zero lift/contact. Assume its gauge marginal is pushed through the exact final normalized noise, with the marked-vacuum amplitude independent of the last outgoing links. This is the setting of [the flat stiffness identity](ACTUAL_RETAINED_TRANSVERSE_STIFFNESS_ESTIMATOR.md). Write its input as \(\mu_0+\Delta\) after division by the positive angular normalization. Here \(\mu_0\) is a probability measure, and the undivided positive-angular restoration estimate is \(\|\Delta\|_{\rm TV}\le\epsilon<1/4\), with the total-variation norm defined as the full mass of \(|\Delta|\). The input needed below is the integrated absolute defect on histories, not merely closeness of the two partition numbers. The [uniform deep restoration proof](UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION.md) supplies this input on its strict subcritical strip under its blocking hypotheses.

For the final product-Haar kernel
\[
 K(V|H)=\prod_e \frac{\exp[\kappa\operatorname{Re}(V_eQ_e(H)^{-1})]}{Z_\kappa},
\]
set \(p=K\mu_0\), \(r=K\Delta\), \(h=K|\Delta|\), \(u=r/p\), \(v=h/p\). Pointwise \(p>0,\ |u|\le v\), and \(\int p\,v\,dV\le\epsilon\) exactly by outgoing normalization. In particular \(G=\{v\le1/4\}\) has \(p(G^{\mathrm c})\le4\epsilon\), and \(p+r\ge3p/4\) on \(G\). The \(V\)-independent true signed normalizing factor has no effect on any log derivative.

Use the same left exponential path \(V_e(t)=e^{tA_e}V_e\) for both laws. For a unit vector in link-color \(\ell^2\), \(\sum_e|A_e|^2=1\), with \(E\) outgoing links, one may take \(B_1=\kappa\sqrt E\), \(B_2=\kappa+\kappa^2 E\) in
\[
 |K'|\le B_1K,\qquad |K''|\le B_2K.
\]
In quaternion units \(|(\log K)'|\le\kappa\sum_e|A_e|\) and \(|(\log K)''|\le\kappa\sum_e|A_e|^2\); these inequalities use no derivative of the actual prediction as a function of the incoming fields. In particular the sensitivities of the earlier hard tag choices are not discarded.

Differentiating the quotient gives \(|u'|\le2B_1v\) and
\[
 u''=\frac{r''}{p}-2\frac{r'p'}{p^2}-u\frac{p''}{p}
       +2u\left(\frac{p'}p\right)^2,\qquad
 |u''|\le(2B_2+4B_1^2)v.
\]
The on-path difference of the two actions is \(-\log(1+u)\). On \(G\) its second derivative in every unit direction thus has absolute value at most
\[
 \frac43(2B_2+4B_1^2)v+\frac{16}{9}(2B_1v)^2
 \le \left(\frac83 B_2+\frac{64}{9}B_1^2\right)v .
\]
Moreover \(\int_{G^{\rm c}}|p+r|\,dV\le5\epsilon\). The same good set works for every direction. The second directional derivatives along the exponential paths are the diagonal of the Riemannian Hessian for the standard product bi-invariant metric. Taking the operator norm at each \(V\) gives the integrated conclusion
\[
 \int_G p(V)\,\big\|\operatorname{Hess}[-\log(p+r)](V)
                     -\operatorname{Hess}[-\log p](V)\big\|_{\rm op}\,dV
 \le \left(\tfrac83 B_2+\tfrac{64}{9} B_1^2\right)\epsilon .
\]
Likewise the gradient error is at most \((8/3)B_1\epsilon\) in integrated norm on \(G\). These are statements about the physical signed gauge density on its large positive-density set and its comparison to the positive angular law. They do not assign a real action at a zero or on a negative-density set.

For \(\epsilon=Ce^{-c\beta^2}\), \(\beta=4\log N\), \(E\le4N^4\), and polynomially bounded \(\kappa\), the errors beat every inverse power. This remains true for a quadratic response against any unit link direction at nonzero Fourier mesh momentum divided by \(4\sin^2(q/2)\), whose reciprocal is \(O(N^2)\). Away from the flat retained background this is just a directional response; spatial/color diagonalization is not assumed.

A *flat prescribed* Hessian cannot be recovered from this integrated assertion alone. Even for the same kernel, a history with all predictions \(+I\) has likelihood at \(V=I\) larger by \(e^{2\kappa E}\) than one with all predictions \(-I\). For those two atomic input laws a prior error \(\epsilon\) can become order one at \(I\); the example is a kernel-level obstruction, not a claim about the Wilson incoming history. At depths where the existing fixed-output comparison applies, use its stronger conditional defect instead: at \(I\), the bounded last-link score and contact in the exact Hessian identity give a pointwise unit-direction error \(O((\kappa+\kappa^2E)e^{-c\beta^2})\). In the remaining subcritical regimes the typical-output theorem still holds without a claim about \(I\).

There is a global version for a regularized Hessian density, not for the bare signed log Hessian. Put \(\sigma=p+r\) and \(A_\sigma=((\sigma')^2-\sigma\sigma'')/(p+h)\) for a given unit direction. Away from \(\sigma=0\) this equals \(\sigma^2[-\log|\sigma|]''/(p+h)\). Direct expansion bounds the difference of the numerators by \((B_1^2+B_2)(2ph+h^2)\). Switching the denominator on the unperturbed term from \(p+h\) to \(p\) costs at most \((B_1^2+B_2)h\); therefore the integrated absolute difference from \(p[-\log p]''\) is at most \(3(B_1^2+B_2)\epsilon\), with no division by the signed density itself. This does not control the unregularized Hessian near its zeros.

For the exact flat Fourier formula, if \(n\) is a shortest periodic representative and \(q\ne0\) is a mesh momentum,
\[
 \frac{1-\cos(q n)}{4\sin^2(q/2)}
  =\tfrac12\left|\sum_{j=0}^{|n|-1}e^{iqj}\right|^2,\qquad
 0\le \frac{n^2}{2}-\frac{1-\cos(q n)}{4\sin^2(q/2)}
  \le \frac{q^2 n^2(n^2-1)}{24}.
\]
The upper bound follows by writing the square as a double sum, using \(1-\cos x\le x^2/2\) and summing \((j-k)^2\). This sharpens the earlier spatial-moment reduction without a continuum Taylor assumption.

The comparison has no critical-mass or continuum credit. It does not bound the positive angular law's connected covariance, establish stiffness across widths, or control multi-source and wave/mass responses. Its scope is the last retained-zero gauge marginal and derivatives on a strict subcritical history. No scoring criteria or ledger entries change.
