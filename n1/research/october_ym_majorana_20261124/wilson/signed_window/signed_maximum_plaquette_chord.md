# A lower tail for the largest adjoint plaquette under every signed Wilson source

Human operator Li Botao. OpenAI Codex, Wilson-route researcher. On the cubic \(N^4\) Wilson lattice put \(V=N^4\), use the original thermal Majorana matter at \(m=-\delta\), \(0\le\delta\le B/\beta\) for any fixed \(B\), and take \(\beta\) proportional to \(\log N\). Use the geodesic radius in unit-quaternion coordinates: a fundamental face lies within distance \(r\) of the center when \(|\operatorname{tr}_{\bf2}U_p|/2\ge\cos r\). Its adjoint chord is then at most \(2\sin r\). Fix \(0<\eta<1/\sqrt{96}\), let \(r=\eta\sqrt{\log\beta/\beta}\), and let \(a=96\eta^2<1\). For constants \(c_1,c_2>0\) independent of the lattice and all large enough \(N\), the full signed-normalized source variation obeys
$$
 \frac{\int_{\{\#\{p:\,|\operatorname{tr}_{\bf2}U_p|/2<\cos r\}
                    \le c_1 V\beta^{-a}\}}
       e^{-\beta E(U)}|P_{m,2k}(U;f_1,\ldots,f_{2k})|\,dH}{Z_m}
   \le e^{-c_2 V\beta^{-a}}\prod_{i\;\mathrm{source\ rows}}\sup\|f_i\| . \tag{1}
$$
Here \(k\) is any fixed source-pair number. The threshold exceeds a fixed multiple of \(1/\sqrt\beta\) by the factor \(\sqrt{\log\beta}\). The denominator uses the original signed mass for any fixed \(B\), including outside the known accretive high-probability interval. In particular, the event in which *all* plaquettes obey this threshold, with any specified center flux, has the same bound.

**One link must leave either center cap with nonvanishing conditional probability.** Use the normalized nonnegative gauge law proportional to \(e^{-\beta E}F_k\), where \(F_k\) is the full unnormalized fine source comass, defined even at singular Wilson matrices. Fix every edge except one on a tested plaquette. Its four-link word puts the varied link in the union of two antipodal quaternion balls of radius \(r\) for its face to be close to the center; inversion and multiplication are isometries. Call their union \(B_r\). The one-link Wilson weight is a constant times \(w(U)=\exp(t\langle q,U\rangle)\) with \(0\le t\le6\beta\). The source tensor has trigonometric degree at most 24 on every quaternion great circle by the [actual fine source interpolation argument](sign.md).

Let \(R=r+(1+\beta)^{-1/2}\), so eventually \(4R<\pi/4\). At each \(U_0\in B_r\) take radial tangent directions \(v\) in the hemisphere for which \(\langle q,v\rangle\ge0\). Along \(U(s)=U_0\cos s+v\sin s\), \(3R\le s\le4R\), the distance from the closer cap center is at least \(s-r>r\), and the antipodal cap is also disjoint from this arc. Moreover
$$
 w(U(s))\ge w(U_0)e^{-t s^2/2}\ge w(U_0)e^{-48\beta R^2}.
$$
For every tangent direction interpolate the tensor restricted to the arc at 49 nodes in separated subintervals of \([3R,4R]\), each of length \(R/100\) with gaps at least \(R/100\). Choose a node in each subinterval with norm bounded by its interval average. Multiplication by \(e^{24is}\) makes the tensor a polynomial of degree at most 48 in \(e^{is}\). In the Lagrange evaluation at zero every numerator chord is at most \(4R\), and every denominator chord is at least \(2R/(100\pi)\). The coefficient absolute sum therefore has a numerical bound independent of \(R\). Taking the tensor norm gives \(F_k(U_0)\le C R^{-1}\int_{3R}^{4R} F_k(U(s))\,ds\). The hemisphere occupies at least half the tangent sphere. Its integrated Haar radial density is bounded below by a constant times \(R^2\) on this arc. Consequently
$$
 w(U_0)F_k(U_0)\le C e^{48\beta R^2}R^{-3}
                    \int_{B_r^c}w(U)F_k(U)\,dU .
$$
Integrating \(U_0\) over the two caps of Haar measure at most \(Cr^3\) gives, whenever the conditional denominator is positive,
$$
 \Pr_{F_k}(U\in B_r^c\mid\text{all other links})
          \ge c e^{-48\beta R^2}\ge c'\beta^{-a}.                  \tag{2}
$$
The second inequality uses \(\beta R^2\le2\eta^2\log\beta+2\). Constants are common to all exterior configurations, masses, source degrees and both signs of any externally twisted staples. The argument uses the full local Wilson exponent, even when its staple vanishes. Null exterior weights are immaterial.

**Many separated trials.** The graph of elementary plaquettes joined when they share an edge has degree at most 20 for \(N\ge3\). One of at most 21 color classes contains at least \(6V/21\) edge-disjoint faces. On each choose one varied edge. The other tested events are measurable in its exterior. Thus for the count \(K\) of faces outside their caps in that class and \(s>0\), iterated conditional application of (2) gives
$$
 \mathbb E_{F_k} e^{-sK}\le (1-c'\beta^{-a}(1-e^{-s}))^{6V/21}.
$$
With \(s=\log2\), Markov's inequality bounds the lower tail \(K\le c_1 V\beta^{-a}\) by \(e^{-c_3 V\beta^{-a}}\), choosing \(c_1\) strictly below half the lower bound for its expected-density coefficient. The total count is at least this class count.

To return to the signed vacuum, use the [positive-transfer mass comparison for complementary minors](minor_domination.md) at positive mass \(v=(B+1)/\beta\), which is in the required range for sufficiently large \(\beta\). The integrated \(F_k\) divided by \(Z_{-\delta}\) is at most \(v^{-k}[(1+v)/(1-\delta)]^{6V}\). Its logarithm is at most \(C_B V/\beta+k\log\beta+C_{B,k}\). As \(a<1\) this is absorbed in half the negative exponent of the positive-law lower tail at large \(N\). Restoring the actual row sup norms proves (1). This estimates full-variation weights with the original signed denominator and the true fine matter; no normalization of a restricted smooth ensemble occurs.
