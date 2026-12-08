# B02: signed four-soft term as a common-intersection row comparison

Condition on the same true exterior as in the four-soft intersection identity. For fixed \(a,a'\) let \(I=\{b:S(a,b),S(a',b)\}\), and let \(P,Q\) be the two actual conditional \(b\)-rows, respectively at \(a,a'\), further conditioned on \(I\). Skip the pair if either row has zero mass on \(I\). With the original intersection probabilities \(q_A\), the signed remainder is exactly
\[
 T_C=\tfrac12\int \nu_A(da)\nu_A(da')\,q_A(a,a')q_A(a',a)\,
 (F(a)-F(a'))(\mu_P(G)-\mu_Q(G)).
\]
The row likelihood is the ratio of the two native Pfaffians at the same \(b\), times a constant independent of \(b\). This follows from the factored bare conditional law; no likelihood approximation has been made.

For \(b,b'\) drawn independently from \(P,Q\) respectively, the bounded swap score \(\chi\) is the same four-corner Pf ratio as before, since the two row normalizers cancel. Writing \(\Delta=\mu_P(G)-\mu_Q(G)\), exchange of \(b,b'\) gives \(\Delta=E_{P\otimes Q}[(G(b)-G(b'))\chi]\). In particular, if \(J=E_{P\otimes Q}\chi^2<1\), Cauchy–Schwarz gives
\[
 |\Delta|^2\le \frac{J}{1-J}\big(V_P(G)+V_Q(G)\big).
\]
Alternatively, for affinity \(\rho=\int\sqrt{dP\,dQ}>0\),
\[
 \rho|\Delta|\le \sqrt{1-\rho^2}\,(\sqrt{V_P(G)}+\sqrt{V_Q(G)}).
\]
Indeed, split \(\rho\Delta\) using \(G-\mu_Q(G)\) and \(\mu_P(G)-G\). In the first term project \(\sqrt{dP}\) orthogonally off \(\sqrt{dQ}\), and in the second project \(\sqrt{dQ}\) off \(\sqrt{dP}\), then apply Cauchy–Schwarz. The log four-corner odds averaged under \(P\otimes Q\) are also exactly the sum of the two row relative entropies, as an extended nonnegative value.

These criteria can exploit similar actual rows on a frequently soft region without counting that region as rare. The required closeness for native marks and the separate covariance of the exterior means remain open.
