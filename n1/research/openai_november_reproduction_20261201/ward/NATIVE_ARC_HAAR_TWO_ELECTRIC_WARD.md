# Native two-electric Haar Ward identity on an open temporal arc

Take the actual one-AP Wilson–Majorana heat history at real mass \(m\)
and coupling \(\beta\), including both ordered separated current pins.
Use open temporal gauge away from the original final holonomy. Let
\(U_e(t)\) be one spatial link on a contiguous interval \(I=[l,r]\)
with both bounding temporal steps away from the seam. Retain the
original temporal and fermionic seam factors in the full integral.
No extra AP trace, fermion measure, or rotor ensemble is introduced.
Fix a color quaternion basis \(I_a\) with \(I_a^2=-1\).

For \(D_a^I f\) vary simultaneously
\(U_e(t)\mapsto e^{s I_a/2} U_e(t)\) for all \(t\in I\).
This is a divergence-free product-Haar vector field on the exact
thermal path integral, even in the presence of its signed Pfaffian.
Write each scalar temporal factor as \(e^{\beta(q_t-1)}\) with
\(W_t=U_e(t+1)U_e(t)^{-1}=q_t+\sum_a w_{t,a}I_a\).
For steps internal to \(I\), \(W_t\) changes by conjugation and \(q_t\)
does not vary; for the two bounding steps one has left multiplication
of \(W_{l-1}\) and right inverse multiplication of \(W_r\). Thus with
\(E_{I,a}=w_{l-1,a}-w_{r,a}\), and \(K\) the entire original scalar
temporal gauge weight,
\[
 D_a^I K= -\frac{\beta}{2} E_{I,a}K,\qquad
 D_{(a}^I E_{I,b)}=\frac{q_{l-1}+q_r}{2}\delta_{ab}.
\]
Parentheses average the two generator orders. In particular the two
actual endpoint \(q\)-contacts have the same sign although the two
electric factors in \(E_I\) have opposite signs.

The same-step pair versus cross-step pair therefore has the exact
**signed** Ward identity against the full native rest \(H\):
\[
 \int K E_{I,a} E_{I,b}H
 =\frac{\delta_{ab}}{\beta}\int K(q_{l-1}+q_r)H
  +\frac4{\beta^2}\int K D^I_{(a}D^I_{b)}H. \tag{1}
\]
Both endpoints are essential. Expanding the left gives the sum of
the two same-step joined contacts minus both ordered mixed terms;
neither is the isolated same-step test of the earlier spectral note.

More generally let \(D^J_b\) be another interval vector field, on the
same or a different spatial edge, with its actual endpoint force
\(E_{J,b}\). The ordered identity is
\[
 \int K E_{I,a} E_{J,b} H
 =\frac2\beta\int K (D^J_b E_{I,a}) H
  +\frac4{\beta^2}\int K D^I_a D^J_b H. \tag{2}
\]
Indeed differentiate \(D^I_a K\) by \(D^J_b\), then move the two
skew Haar derivatives by integration by parts in reversed order.
In (2) the differentiated force is not replaced by its symmetric
part. An endpoint wholly inside the other interval can have an
adjoint rotation of its \(w\) coefficient even when its scalar \(q\)
does not change. Distinct spatial edges have no mutual kinetic
contact in this open gauge. Their magnetic and fermionic source
variations are still included in \(H\). A further gauge-dependent
color transporter multiplying the pair also belongs inside \(H\),
so the differentiated transport is not silently dropped.

## Antisymmetric electric color: exact cancellation of the scalar contact

When \(I,J\) are on the same spatial edge, let \(L_t=1_{t+1\in J}\),
\(R_t=1_{t\in J}\) at each endpoint \(t\in\{l-1,r\}\) of \(I\), with
signs \(\sigma_{l-1}=+1,\sigma_r=-1\). The ordered differentiated force
has the exact color tensor
\[
 D^J_b E_{I,a}
 =\tfrac12\sum_{t\in\partial I}\sigma_t
    [(L_t-R_t)\delta_{ab}q_t+(L_t+R_t)\epsilon_{bca}w_{t,c}] .
\]
Indeed \(D^J_b W_t=L_t I_bW_t/2-R_t W_t I_b/2\).
Contract with \(\epsilon_{abd}\) in (2). The complete scalar
\(q\)-contact **cancels exactly** by color antisymmetry, leaving
an ordered *linear* electric contact:
\[
 \int K (E_I\times E_J)_d H
 =\frac2\beta\int K
     \sum_{t\in\partial I}\sigma_t(L_t+R_t)w_{t,d}\,H
  +\frac4{\beta^2}\int K
     \sum_{ab}\epsilon_{abd}D^I_aD^J_b H.
\]
For different spatial edges the endpoint kinetic contact is zero.
If two colors occur as a commutator inside a transported clover
coefficient, this formula applies after grouping its actual
endpoint-difference marks and keeping the gauge transport in
\(H\). It does not prove that all cubic transport contributions
have this shape or that their leftover linear contacts combine
with the mass times the entire original clover. For the equal-arc check, \([D_a^I,D_b^I]=-\epsilon_{abc}D_c^I\)
because the vector fields differentiate left multiplication of the
arguments. Thus the antisymmetric ordered derivative becomes
\(-D_d^I H\); by one Haar summation by parts its integral is
\(-\beta\int K E_{I,d}H/2\), exactly canceling the linear contact above.
This reproduces \(E_I\times E_I=0\) without changing the order of
any derivative. It does not reduce distinct ordered arcs.

## Actual full current response

Let the retained canonical orientation of the finite fermion
integral have skew matrix \(M=C D_W(U)\). Write the original
complete current-probe Grassmann word, with all transports and
gamma factors, as \(\mathscr J(U,\lambda)\), and the original
magnetic action weight as \(e^{S_s}\). At each fixed gauge field
\[
 H=e^{S_s}\int d\lambda\,
          e^{-\lambda^TM\lambda/2}\mathscr J .
\]
Put \(L_I=D_I S_s-\lambda^T(D_I M)\lambda/2\), suppressing the fixed
color index. For the ordered response in (2) the exact expression is
\[
 D_I D_J H=e^{S_s}\int d\lambda\,e^{-\lambda^TM\lambda/2}
 \left[
   D_I D_J\mathscr J
   +L_I D_J\mathscr J+L_J D_I\mathscr J
   +(D_I L_J+L_I L_J)\mathscr J
 \right].
\]
The source derivatives include every link shared by a transported
clover leaf and the probe. The two bilinear terms in \(L_I L_J\)
retain the **full** four-gluino insertion. The term \(D_I L_J\)
retains the second Wilson response, with the same Pfaffian
orientation, and the magnetic action contact. This calculation
is a polynomial Grassmann differentiation, including at zeros
of the oriented Pfaffian. It never uses an inverse Wilson operator
or positivity of the signed gauge integrand.

Divide throughout by the unchanged physical \(N^3Z_N\) and use the
same mass in every mark. If both independent thermal histories are
needed, apply the identity to each ordered history separately before
multiplying them. Equation (1) identifies a genuine cancellation
*provided the complete tensor collects into the two-endpoint
difference*: joined same-step contacts and cross-step contacts
combine into a single actual twice-varied rest, plus the explicit
known \(q\)-contact. The complete \(m\chi+L_{\rm transport}
+K_{\rm transport}\) defect has not been shown to have that tensor
form. Nor is the twice-varied full source bounded at the evolved
current norm scale. Thus (1)–(2) are an exact Ward reduction and a
gate for the cancellation, not an \(N^{-2}\) estimate. No score.
