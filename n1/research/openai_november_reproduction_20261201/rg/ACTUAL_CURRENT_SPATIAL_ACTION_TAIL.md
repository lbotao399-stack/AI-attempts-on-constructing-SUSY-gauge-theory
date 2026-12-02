# Actual-current tail for the spatially averaged Wilson plaquette action

Use the positive potential-centered transfer and complete coherent current of [PR #292, eqs. (8), (10), and (15)–(18)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md), with \(\beta\ge1,\ 3\mid N,\ N\ge36,\ m\) on its compact negative-mass interval. Put \(V=N^3\), \(S_W=\sum_{p\ \rm spatial}(1-\tfrac12\operatorname{tr}U_p)\), and \(\widehat T=T/\|T\|_{\rm kin}\). The full pointwise matter bound and the actual kinematic transfer normalization give the positive operator inequality
\[
 0\le\widehat T\le e^C e^{-\beta S_W},\quad
 C=V\big[39/2+6\log(m+7)+3\log1536+(9/2)\log\beta\big].
\]
Here \(e^{-\beta S_W}\) acts by multiplication on the gauge cut. The convention for the potential-centered transport matters: this is not a statement about an independently gauge-sampled plaquette or about a nearby changed insertion.

Let \(Z(a,b)=\sum_j\|\widehat T^{a/2}J_j\widehat T^{b/2}\|_{\rm HS}^2\) with the complete coherent \(J_j\). In [the original-source arc estimate](WARD_AVERAGED_KINETIC_LOG_TAIL.md) the proof of \(Z(a-1,b)/Z(a,b)\le R^{16/5}\) and the analogous right inequality relies on the complete two inverse forms and transfers under the same polar representation change. Thus these inequalities hold in the present potential representation for \(a=t-2,\ b=N-t-2,\ t=N/3\), with \(R=\exp[V(2240+64\log\beta)]\).

The multiplication spectral projector \(P_s=1_{\{\beta S_W\ge s\}}\) preserves Gauss. Direct compression of the positive operator inequality yields
\[
 \|P_s\widehat T^{1/2}\|^2=\|P_s\widehat T P_s\|\le e^{C-s}.
\]
Consequently the normalized full propagated left-current state satisfies
\[
 \Pr_{\rm current}(\beta S_W\ge s)
  =\frac{\sum_j\|P_s\widehat T^{a/2}J_j\widehat T^{b/2}\|_{\rm HS}^2}{Z(a,b)}
 \le \min\{1,e^{C+(16/5)\log R-s}\}.
\]
The right state yields the same bound. There is no subtraction of two signed averages: the probability is defined by the actual positive transferred current norm with the original antiperiodic trace and conjugate marks. No logarithm of a noncommuting product is needed.

With \(3V\) spatial plaquettes, the \(p\)-th norm of \(S_W/(3V)\) is at most \([C+(16/5)\log R+(p!)^{1/p}]/(3V\beta)\) for positive integer \(p\), by stochastic domination by a shifted exponential. In particular the spatially *averaged* defect has all fixed moments \(O((\log(2+\beta)/\beta)^p)\); above this scale by a sufficiently large constant the tail is exponential in \(V\log(2+\beta)\). Independently uniformly drawn plaquette tuples have the same product moments by exact summation. No claim is made for fixed adjacent marked plaquettes, temporal plaquettes, changed current tensors or an unpropagated original gauge field. The previous kinetic-log tail and the present potential tail control complementary averages, not a joint probability on their noncommuting observables. The interacting endpoint and score remain unchanged.
