# Original separated-source sewing: dominated collar matching and penalty moments

Use the actual rough-collar sewing with literal AP, \(\beta=3\log N/\pi^2\), and the exact neutral separated-source weight \(J\) (including source-saturated neutral null configurations). Let \(\mu_J=J\,d\mu_\beta/c_1\). Write \(\sigma(d\kappa)\) for its collar marginal, \(p_j(\kappa)\) for its conditional left-label probabilities, and \(\mu_{\kappa,j}\) for the true conditional neutral \(J\)-law at label \(j\). This uses one common frozen collar, not an independent re-sampling of collars. Adjacent neutral labels sew to opposite charge-four outputs. With fixed reflected separated profile pair \(W_\pm\in[0,1]\), the native calibrated sewing bound reads
\[
 A_{++,W}/c_1\ \ge c\,\mathcal H,\quad
 \mathcal H=\int\sigma(d\kappa)\sum_j\sqrt{p_jp_{j+1}}\,
                  \sqrt{\mathbf E_{\mu_{\kappa,j}\times\mu_{\kappa,j+1}}\mathcal B}.
\]
Here \(\mathcal B=W_+W_-\exp(-F)\), with
\[
 F=C(T_1+T_2)+\log(1+T_1)+\log(1+T_2)+\Xi_++\Xi_- .
\]
The \(T_i\) are the original incoming compensated inverse moment. The outgoing \(\Xi\)'s are the true nonzero-mode logarithmic costs. If either output fails minimal charged nullity, set its effective \(W\) to zero and discard that pair in weighted moment expressions. The two physical \(N^2\) calibration factors cancel against the extracted charged quartet factors in the pair comparison; no vacuum normalizer is added.

## A matching with both incoming marginals dominated by the exact source law

Form the subprobability law
\[
 d\Pi=\sigma(d\kappa)\sum_j \min(p_j,p_{j+1})\,
               d\mu_{\kappa,j}(U_1)d\mu_{\kappa,j+1}(U_2).
\]
Its total mass is \(1-\operatorname{TV}(P,P^{\leftarrow})\), with \(P=\sigma(d\kappa)p_j(\kappa)\) and \(P^{\leftarrow}=\sigma(d\kappa)p_{j+1}(\kappa)\) on collar and integer label. This is exactly the overlap of the native label law with its unit translate. Both full incoming configuration marginals of \(\Pi\) are dominated by \(\mu_J\): for the first use \(\min(p_j,p_{j+1})\le p_j\), for the second reindex by \(j+1\). In particular one can apply an original neutral source moment to either input without a separate exterior likelihood bound.

With \(\mathcal M=\int\mathcal B\,d\Pi\), one has
\[
 \mathcal M\le\mathcal H\le\sqrt{2\mathcal M}.
\]
For the lower inequality use \(a\le\sqrt a\) for \(a\in[0,1]\) and \(\min(p,q)\le\sqrt{pq}\). For the upper inequality, write each integrand as the square root of the product of \(\min(p,q)\mathbf E\mathcal B\) and \(\max(p,q)\), and use Cauchy–Schwarz and \(\sum_j\max(p_j,p_{j+1})\le2\). Thus uniform positivity of the exact sufficient sewing expression is equivalent to positive accepted mass under this dominated matching, not equivalent to positivity of the full physical coefficient. The bound \(\mathcal H\le2\,\mathbf E_\sigma\sqrt{p_{\rm even}p_{\rm odd}}\) is necessary for this method, by splitting the sum into its two oriented parity transitions. Parity overlap alone does not imply adjacent overlap.

## Replace pointwise penalties by actual marked moments

Let \(D=\sqrt{W_+W_-}\) on eligible outputs, zero otherwise, and \(V_{\rm sh}=\int D\,d\Pi\). Retaining \(\sqrt{\mathcal B}\) in the lower comparison and using Jensen under the probability \(D\,d\Pi/V_{\rm sh}\) gives
\[
 \mathcal H\ \ge\ \int D e^{-F/2}\,d\Pi
 \ \ge\ V_{\rm sh}\exp\!\left[-\frac{1}{2V_{\rm sh}}
                                   \int D F\,d\Pi\right].
\]
The first inequality uses \(\mathbf E\sqrt{\mathcal B}\le\sqrt{\mathbf E\mathcal B}\). Because \(D\le1\) and both marginals are dominated,
\[
 \int D F\,d\Pi
 \le 2(C+1)\mathbf E_{\mu_J}T +\int D(\Xi_++\Xi_-)\,d\Pi .
\]
One may instead retain the sharper incoming weighted moments. This provides a sufficient finite set of native estimates: positive matched outgoing visibility, an incoming moment under the true \(J\)-law, and a visibility-weighted outgoing compensation moment. It requires no uniform conditional fifth gap or uniform per-field penalty. The arguments establish neither an actual positive visibility bound nor bounds on the source-weighted moments along the running cutoff. No original gate or score changes.
