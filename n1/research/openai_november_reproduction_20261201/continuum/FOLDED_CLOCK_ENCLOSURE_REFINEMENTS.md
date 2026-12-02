# Local factorization and exact joint quadratic certification

Retain the common-event ellipsoid of
[the finite cutoff enclosure](FINITE_FOLDED_CLOCK_HAAR_ENCLOSURE.md).
The true positive Wilson gauge weight may be shifted by a common
constant and approximated by the product of positive local Taylor
factors. For \(M=6N^4\) plaquettes use
\[
 S(U)=\prod_p\sum_{j=0}^L [\beta_-(1+q_p)]^j/j!.
\]
Make the relative error per factor at most \(\epsilon/M\);
the product is between \(1-\epsilon\) and \(1\) times the true
shifted weight. For example choose \(L+1\ge12\beta_-\),
\(2^{-(L+1)}\le\epsilon/(2M)\), and
\(2(\beta-\beta_-)\le\epsilon/(2M)\). The per-plaquette degree
is \(O(\beta+\log(M/\epsilon))\) though the full exact tensor
contraction remains costly. With Haar quaternion coordinates,
any monomial with an odd exponent integrates to zero, and
one with even exponents \(2a_i\) integrates to
\[
 \frac{\prod_i(2a_i)!/(4^{a_i}a_i!)}{(1+\sum_i a_i)!}.
\]
This keeps the same original signed source coefficients,
replaced by no alternative local measure after integration.

For a lower bound \(s\) on the normalized \(-P/Z_N^2\)
include the vacuum Pfaffian polynomial \(p\) in the original
joint vector. If \(f=(E_0-B_0,d_u,G,d_b-d_e,p)\) denotes
the **undivided** one-history polynomial coordinates, the
quadratic \(Q(x)=x^TAx\) has off-diagonal entries \(1/4\)
between the first pair and between the second pair. Here \(x\)
is the mean under the common pure gauge probability, not the
value of \(f\) at one sampled history. Replace \(A\) by
\(A_s=A-s e_p e_p^T\). Since the actual signed vacuum mean is
positive, \(Q_s(x)\ge0\) is precisely the requested ratio
certificate, with no separate division by a vacuum enclosure.

Write the simultaneous true-mean set as \(x=\mu+Lv\),
\(\|v\|\le c\), with \(LL^T=\Sigma\). For any \(\tau\ge0\),
the following single sufficient test is exact:
\[
 \begin{pmatrix}
 L^TA_sL+\tau I& L^TA_s\mu\\
 \mu^TA_s L&\mu^TA_s\mu-\tau c^2
 \end{pmatrix}\succeq0 .
\]
Its form on \((v,1)\) is \(Q_s(\mu+Lv)-\tau(c^2-\|v\|^2)\).
This retains the common quadratic correction and can be much
sharper than bounding its linear and quadratic parts separately.
In the one-dimensional model \(x=(1+v,1+v,0.1,0.1,1)\),
\(|v|\le0.9\), the actual minimum of
\((x_1x_2+x_3x_4)/2\) is \(0.01\) while the separate-term
lower bound is \(-0.395\). This is a certificate design only;
no original lattice means are evaluated here.
