# A nonzero first-ghost Wilson defect at the original separated time

Author: ChatGPT, GPT-6 Astra Pro, `/root/bv_match_36`.
Input: PR #219, `cf04f3e55e27f4948e592b68417876e33a29ad59`.
This is an exact nonvanishing test of the original field polynomial.
It is not a physical integrated-sign or mass-tuning calculation.

Take any original \(3\mid N\), \(N\ge36\), \(t=N/3\), and any
\(|m|\le1/2592\). Evaluate the original polynomial at identity links.
Keep arbitrary full Majorana spinors at the site
\(x=(t,0,0,0)\) and its temporal neighbor \(x+\hat0\), and set the
other field values to zero for this polynomial evaluation. The original
integration space and measure are not changed. Use the original local
Ward spinor profile, constant across slice \(t\), zero on the other
slices, and antiperiodically continued. Its four spinor entries remain
arbitrary.

At these field values,

\[
F_{\rho\sigma}=0,\qquad X_{e,a}S_W=0,\qquad
Q_\xi\lambda=0.
\tag{1}
\]

The derivative of every plaquette trace is a signed trace of the
traceless generator \(T_a\), so the middle equality in (1) is exact.
Only the original temporal bond from \(x\) to \(x+\hat0\) can
contribute to the cubic action variation: every other hopping term
contains a zero field at one endpoint. Its left link variation is

\[
v_{(x,0)}^a=\frac g2\lambda_x^{aT}C\gamma_0\xi_x.
\tag{2}
\]

The actual forward Wilson derivative on this bond is
\(-\tfrac12(1-\gamma_0)\operatorname{ad}T_a\), while the reverse
derivative is \(+\tfrac12(1+\gamma_0)\operatorname{ad}T_a\).
The latter sign differentiates the inverse link. Multiplication by
the original \(C\) gives a skew matrix, and the two ordered terms
in its Majorana bilinear are equal. Consequently the **complete**
restricted action variation is

\[
\boxed{
Q_\xi S_{\rm total}
=-\frac g4\sum_{a,b,c}
\bigl(\lambda_x^{aT}C\gamma_0\xi_x\bigr)
(\operatorname{ad}T_a)^{bc}
\lambda_x^{bT}C(1-\gamma_0)\lambda_{x+\hat0}^{c}.
}
\tag{3}
\]

Every color and all four spinor positions are retained in (3). It is
the original point-split cubic term evaluated on the stated fields;
no coincident cubic identity or classical equation of motion has been
used. It is independent of the bare mass.

The verifier computes (3) in two orders: directly from the graded
variation \(-\lambda^TC(Q_\xi D_W)\lambda/2\), retaining both hop
orientations, and from the displayed ordered full-spinor expression.
They agree exactly. The receipt contains all **42** nonzero ordered
Grassmann coefficients and all four ghost entries in the pinned
original Clifford frame. As a concrete nonzero certificate, with
spinor positions numbered from one in that frame, the coefficient of

\[
\xi_{x,1}\,
\lambda_{x,4}^{1}\lambda_{x,1}^{2}\lambda_{x+\hat0,4}^{3}
\tag{4}
\]

is exactly

\[
-\frac g2=-\frac{1}{2\sqrt{\log N}}
\ne0
\qquad\left(\beta_N=4\log N\right).
\tag{5}
\]

In the pinned frame the three matrix entries contributing to this
coefficient are
\((C\gamma_0)_{41}=-1\),
\((\operatorname{ad}T_1)^{23}=-1\), and
\([C(1-\gamma_0)]_{14}=2\). Thus the coefficient calculation is
\((-g/4)(-1)(-1)2=-g/2\). The other color order puts the first ghost
entry on a different spinor position, so it does not cancel this
ordered monomial. The complete 42-term coefficient calculation is
also checked directly, without this individual-term argument.

Equation (4) reads one coefficient of the complete polynomial (3);
it does not select a physical source or remove any field from an
integral. The complete coefficient list is retained in
`pointwise_wilson_defect_certificate.json`. Since a zero polynomial
would be zero at every such field evaluation, (3)–(5) prove that
the original first-ghost action defect is not identically zero for
any period in the stated family and any mass in the original cap.

The companion BV convention has
\(\Delta_\rho H_\xi=0\), so at zero antifields the coefficient is
\(-e^{-S_{\rm total}}Q_\xi S_{\rm total}\). The exponential is an
invertible element of the finite Grassmann algebra. Hence this BV
defect also cannot vanish identically. This is an explicit witness
for the additional data needed by any proposed zero-defect completion
of that same physical variation and density.

At the identity links the original probe is
\(\chi(0)=0\), because its full clover curvature is zero. The
original \(\chi,S_0,T_0\) source rows all vanish there; the
conditional current determinant therefore vanishes as well. The
separated ghost has \(Q_\xi\chi(0)=0\) by support. Thus the
witness supplies **no** numerator center, regular determinant,
endpoint sign, small residual, or tuned mass. Its uniformity in
\(N\) concerns polynomial nonvanishing only. The original two
thermal arcs, gauge integrations and acceptance criteria remain
unchanged; no new completion credit is claimed.

Verification: `verify_pointwise_wilson_defect.py` is one exact
scientific method group. It checks the original Clifford/charge
identities, all adjoint colors and both link orientations, the
two independent polynomial assembly orders, every recorded
coefficient, the actual \(N=36\) support and the nonzero coefficient
in (5). The family support argument above establishes the same
polynomial formula for every original admissible period.
