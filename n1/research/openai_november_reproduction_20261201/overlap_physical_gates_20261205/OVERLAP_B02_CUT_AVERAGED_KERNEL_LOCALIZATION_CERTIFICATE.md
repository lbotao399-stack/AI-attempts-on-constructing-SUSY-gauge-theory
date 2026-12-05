# B02: a finite cut-averaged kernel certificate implies a true ambient counterexample

This is an exact route from finite cut-integrated diagnostic matrices to genuine unrestricted physical B02 tests. A frozen complete gauge-field sign, a positive Pfaffian, and a numerator integral at fixed exterior are not B02 tests by themselves. Here all crossing links are integrated exactly, and a strict sign survives ambient integration over the two half fields by invariant localization.

Let \(X\) be the product of actual gauge-link groups for one positive half, with normalized Haar \(\mu\). Identify the negative copy by the actual time reflection. Let \(Z\) be the product space of all crossing links, at **both** AP cuts, with product Haar \(\nu\). The splitting is by independent link coordinates only; the Wilson action and overlap matrix still couple the variables. For fixed continuous covariant positive-half hole fields \(v_i:X\to {\mathbb C}^{12V_+}\), write
\[
 K_{ij}(x,y)=\int_Z e^{-S_W(\theta x,y,z)}
  \,\mathcal B\bigl(\Theta O_{v_i(x)},O_{v_j(y)};A_{-+}(\theta x,y,z)\bigr)\,d\nu(z).
\]
Here \(\mathcal B\) is the actual signed linear mixed-block Berezin coefficient from one-hole saturation, not an entry of the propagator. No reweighting, fixed crossing fields, or positivity assumption for the overlap measure enters. Where useful, the exact center reduction can integrate the binary cut variables first. Scalar factors used to localize \(x,y\) are gauge invariant on \(X\); covariance of \(v_i\) and the change of variables on \(Z\) make \(K_{ij}\) separately half-gauge invariant. Reflection Hermiticity is inherited from the original physical sesquilinear form.

## How to turn a strict point matrix into legitimate ambient test observables

Choose finitely many half fields \(x_i\) and assume for **each** pair \((x_i,x_j)\), including each diagonal, one can exhibit at least one genuine cut field for which the Hermitian Wilson kernel \(H_W\) is invertible. Then \(K_{ij}\) is continuous at \((x_i,x_j)\). For each \(i\), choose a nonnegative continuous invariant bump \(f_{i,r}\) supported within distance \(r\) of the half gauge orbit of \(x_i\), normalized by \(\int_X f_{i,r}\,d\mu=1\). Such a bump exists: average a continuous metric over the compact site gauge group, use distance to the compact orbit, and take a positive cutoff near that orbit. Haar has full support on the link space, so the normalization is positive. Each individual bump is bounded for fixed \(r\); no uniform bound as \(r\downarrow0\) is required. One can also multiply all bump observables by a common small factor after fixing \(r\), preserving the sign if bounded size is desired.

For \(F_i=f_{i,r}O_{v_i}\), the original physical Gram is
\[
 G^{(r)}_{ij}= Z_{\rm phys}^{-1}\int_{X^2}
 f_{i,r}(x)f_{j,r}(y)K_{ij}(x,y)\,d\mu(x)d\mu(y).
\]
By independent Haar link coordinates, not independent physical halves, this equality includes the unmodified full interacting weight. Separate gauge invariance and continuity at the nominal point give
\(Z_{\rm phys} G^{(r)}_{ij}\to K_{ij}(x_i,x_j)\). If the finite matrix has a certified negative eigenvalue, the corresponding linear combination of these fully legal odd observables has negative original \(Z_{\rm phys}G^{(r)}\) for small enough \(r\). More quantitatively, if the nominal raw matrix satisfies \(c^*Kc\le-\rho\|c\|_2^2\) and each entry varies by at most \(\epsilon\) on the chosen bump support, then the localized form obeys \(c^*Z_{\rm phys}G^{(r)}c\le-(\rho-n\epsilon)\|c\|_2^2\) for \(n\) probes. A verified \(\epsilon<\rho/n\) therefore produces a true finite-cutoff violation with explicit bounded bump widths. Neither factor \(Z_{\rm phys}>0\) nor the individual positive Haar bump integrals have to be evaluated to determine the sign.

## Continuity proof and usable modulus

For a fixed nominated pair, \(\det H_W(\theta x_i,x_j,z)\) is real-analytic in \(z\) on the connected product of crossing-link SU(2)s. The exhibited nonsingular cut implies it is not identically zero; its zero set is Haar-null. At every other cut the sign matrix and the scalar integrand vary continuously in the half variables. All integrands are bounded at fixed cutoff because the Wilson density, chosen hole fields, and overlap operator norm are bounded. Dominated convergence yields the needed pointwise continuity. Existence of a single nonsingular field for the global lattice would instead only give a Fubini almost-everywhere conclusion about pairs; that does **not** guarantee continuity at a chosen diagonal, which is why the individual cut witnesses matter.

For a quantitative version, set \(E_\delta^{ij}=\{z:\operatorname{dist}(0,\sigma H_W(\theta x_i,x_j,z))<2\delta\}\). Take \(r\) small enough that the explicit fixed-cutoff Lipschitz bound for the Wilson kernel under half-link changes is \(Lr\le\delta\). At nominal good cuts, both endpoints have gap \(\delta\), and the resolvent identity gives
\[
 \|\operatorname{sgn} H_W-\operatorname{sgn}H'_W\|
 \le \frac{\|H_W-H'_W\|}{\pi}
          \int_{\mathbb R}\frac{dt}{\delta^2+t^2}
 =\frac{\|H_W-H'_W\|}{\delta}.
\]
This follows by subtracting the symmetric real-line resolvent integrals for the two sign matrices; the difference is absolutely integrable. On the discarded cuts use the unconditional norm bound and retain the original Wilson factor. For fixed-cutoff continuous Lipschitz probe fields this gives, with computable \(C_{ij}\) including the physical action normalization and Wilson-density supremum,
\[
 |K_{ij}(x,y)-K_{ij}(x_i,x_j)|
   \le C_{ij}\{r + Lr/\delta + \nu(E_\delta^{ij})\}.
\]
For merely continuous probes replace \(r\) in their contribution by their modulus. Thus one can preselect deterministic half fields and concentrate computation on a few **true cut Haar** integrals and cut-kernel small-gap probabilities. The null-set result implies \(o(1)\) only at fixed cutoff. Both diagonal and off-diagonal crossing integrations must be physically computed: replacing any of them by a fully frozen exterior fixture, a ground-state maximizer, or a free-field Pfaffian changes the sign problem. No cut matrix has yet been assigned a signed eigenvalue, and neither B02 nor score is changed.