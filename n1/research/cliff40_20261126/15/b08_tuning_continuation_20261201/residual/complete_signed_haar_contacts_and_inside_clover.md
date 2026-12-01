# Complete signed Haar contacts and the inside-clover insertion

1 December 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/signed_estimate`. Research input:
`921a1441fc3c99e454e96e083ce8881ceb7313ac`.

**An exact source-contact calculation; no signed endpoint or residual
sequence is proved.** The inherited Haar integration by parts and finite
Ward functional are not claimed as new. This note maps their complete
contacts to the contemplated inside-clover estimate and evaluates the
nonzero action contact on the actual source-active kernel constructed
by `/root`. The kernel construction and its cofactor formula are credited
to that companion calculation. The centered-time cancellation is retained.

## 1. Differentiate the original source polynomial before estimating it

Keep the original full matrix, source and orientation,

\[
S_f=\tfrac12\lambda^T C D_W(m)\lambda,
\qquad d_C\lambda=d\lambda/\operatorname{Pf}(C),
\qquad \chi_t=\sum_{\mathbf x}\chi(t,\mathbf x).
\tag{1}
\]

The conditional two-source matrix before Haar integration is

\[
\widehat{\mathcal G}^{\chi}_{ab}(U,m)
=\int d_C\lambda\,e^{-S_f}\,\chi_{t,a}\chi_b(0).
\tag{2}
\]

The hat in (2) denotes the complete original Pfaffian source polynomial,
including its value on every singular chart. For an original left link
derivative \(X_{e,j}\), exact differentiation gives

\[
\boxed{\begin{aligned}
X_{e,j}\widehat{\mathcal G}^{\chi}_{ab}
=\int d_C\lambda\,e^{-S_f}\Big[&
(X_{e,j}\chi_{t,a})\chi_b(0)
+\chi_{t,a}(X_{e,j}\chi_b(0))\\
&-\tfrac12\chi_{t,a}\chi_b(0)
 \lambda^TC(X_{e,j}D_W)\lambda\Big].
\end{aligned}}
\tag{3}
\]

The first two terms differentiate every original clover leaf and every
transported source coefficient. The last term differentiates both
oriented Wilson hops, with their original gamma matrices and seam signs.
It has four gluino positions. All four spinor outputs in each source
remain. Equation (3) is a polynomial identity; it uses neither an inverse
Dirac matrix nor an inverse Pfaffian. The same formula applies to the
complete original \(S_0,T_0\), their centered differences, or the
inside-clover insertion, by differentiating that entire source.

For a smooth gauge-dependent coefficient \(H_{e,j}\), multiply (3) by
the original Wilson weight and integrate Haar. With its matrix order
fixed as written, the weighted-force identity is

\[
\boxed{\begin{aligned}
&\int dU\,e^{-S_W/g^2}
 H_{e,j}\frac{X_{e,j}S_W}{g^2}
                      \widehat{\mathcal G}^{\chi}\\
&\quad=\int dU\,e^{-S_W/g^2}
 \left[(X_{e,j}H_{e,j})\widehat{\mathcal G}^{\chi}
       +H_{e,j}X_{e,j}\widehat{\mathcal G}^{\chi}\right].
\end{aligned}}
\tag{4}
\]

Thus the factor \(g^2=4/\beta_N\) obtained by removing a gauge force
comes with both differentiated source rows, the differentiated
coefficient, and the four-gluino term in (3). It is not a bound for
any of these terms relative to the physical current. Dividing (4) by
the original \(Z_N\) does not differentiate \(Z_N\): it is a number
after the complete Haar integral, not a function of the link being
integrated. No normalized conditional signed density is substituted.

## 2. The exact force and the original cubic Ward contact

The inherited endpoint-averaged force is

\[
E_\mu^j(x)=-\tfrac12\left[
 X_{(x,\mu),j}S_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
                    X_{(x-\mu,\mu),k}S_W\right].
\tag{5}
\]

For any original ordered spectator \(O\), applying (4) to this
specific coefficient gives

\[
\begin{aligned}
\langle\gamma_\mu E_\mu^j\lambda_x^j O\rangle
={}&-\frac{g^2}{2}\sum_{\mu,j}\Big\langle
 \gamma_\mu\lambda_x^j\Big[
 X_{(x,\mu),j}O+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
                       X_{(x-\mu,\mu),k}O\Big]\Big\rangle\\
&+\frac{g^2}{4}\sum_{\mu,j}\Big\langle
 \gamma_\mu\lambda_x^j
 \left[\lambda^TC\left(
 X_{(x,\mu),j}D_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
              X_{(x-\mu,\mu),k}D_W\right)\lambda\right]O
 \Big\rangle .
\end{aligned}
\tag{6}
\]

The sums over the direction and color labels on the left of (6) are
understood in the same way as on the right. No derivative of the incoming
adjoint factor has been suppressed: its contracted Haar divergence is
exactly

\[
\sum_kX_{(x-\mu,\mu),k}
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}=0.
\tag{7}
\]

For each contracted label \(k\), the \(k\)-column of the original
adjoint generator vanishes because \([T_k,T_k]=0\). The incoming
coefficient therefore has zero contracted Haar divergence; it is not
treated as a constant matrix.

For the actual probe \(O=\chi_b(0)\) and the original sink
\(x_0=N/3\), \(N\ge36\), the links in (6) are disjoint from every
probe clover leaf. Its first line is therefore zero. The second line
is exactly the original point-split cubic Ward term times that probe.
The force and cubic term are equal under this specific signed physical
integral; neither is individually set to zero. Coincident or overlapping
sources retain the entire first line.

## 3. What remains in the inside-clover recurrence

Use \(\Phi\) for the complete last two insertion lines of the
inherited inside-clover identity, with their original opposite signs.
Combining that all-field identity with the original full current
divergence, before either gauge or fermion integration, gives

\[
\boxed{\begin{aligned}
\Phi_t={}&\frac{\chi_{t+1}+\chi_{t-1}}2-\chi_t\\
&+\sum_{\mathbf x,j}\gamma(F^j)(W\lambda)^j
 -R_t+\sum_{\mathbf x,\mu,j}\gamma_\mu E_\mu^j\lambda^j .
\end{aligned}}
\tag{8}
\]

Here \(W\lambda\) is the original Wilson Laplacian acting on the
gluino; it is distinct from the already established scalar Wronskian
\(W\) below, as in the inherited sources. The complete \(R\)
contains the product term, Bianchi term and the difference between the
clover divergence and the exact gauge force. None of them is removed.

In particular the explicit force in (8) cancels the force part inside
\(R_{\rm force}\) if these two terms are expanded. Equation (8) does
not turn the original coupling-independent \(\Phi\) into a pure
Wilson-action derivative. The inherited on-shell coefficient test
already excludes that force-only reduction.

After inserting the actual separated probe, (6) identifies the force
term in (8) with the complete cubic term in \(B_0\). Consequently,
in the original two readouts and their unchanged normalization,

\[
\boxed{
\ell_i(\mathcal G^\Phi)
=\frac{c_i(t+1)+c_i(t-1)}2-c_i(t)+b_i(t),
\qquad i=1,2.}
\tag{9}
\]

This is an exact map between the source descriptions, not a smallness
estimate for \(b_i\) or \(\Phi\). The original identities therefore
retain exactly the signed combinations

\[
\begin{aligned}
\frac{2P}{Z_N^2}
={}&(1+m)W
 +\tfrac12\partial_0^c[c_2(t)^2-c_1(t)^2]\\
&+(\partial_0^c c_1)\ell_1(\mathcal G^\Phi)
 +G_+\ell_2(\mathcal G^\Phi),\\
G_+\frac{\widehat\delta}{Z_N^2}
-c_1\frac{P}{Z_N^2}&=-W\tau_1,
\qquad G_+=-\partial_0^c c_2.
\end{aligned}
\tag{10}
\]

The first two terms in the first line of (10) have the previously
proved reference bounds. This computation supplies no bound for its
last two terms relative to \(W\), and no nonvanishing of the original
\(\widehat\delta\) where needed. A same-current first-order Haar-form
estimate requires an equality placing (3), including its action contact,
on precisely the completely sewn current column. Equations (3)--(9)
do not supply that equality.

## 4. A nonzero original action contact at the actual lower cap

The [companion source-active kernel][kernel] proves the full original
\(N=39\) matrix has exactly four zero modes at its displayed constant
links and mass \(-1/2592\). It also evaluates every clover leaf and all
four source outputs. Its construction, kernel proof and source
saturation are inherited within this packet, not repeated awards here.

To differentiate those actual links while keeping the bare mass fixed,
write their spatial adjoint cosine as \(1-w\), and call the fixed bare
mass \(r\). Thus the original links along the curve are

\[
U_0=2T_3,\quad U_3=I,\quad
U_1(w)=\sqrt{1-w/2}\,I+\sqrt{2w}\,T_1,\quad
U_2(w)=\sqrt{1-w/2}\,I+\sqrt{2w}\,T_2.
\tag{11}
\]

Every original link in either spatial direction varies together; all
other links and the bare mass are fixed. Its tangent is the exact sum
of original left derivatives

\[
\partial_w=
\frac1{\sqrt{2w-w^2}}
\sum_x\left[X_{(x,1),1}+X_{(x,2),2}\right].
\tag{12}
\]

The exceptional real temporal character is \((-1)^{x_0}\), with zero
spatial momentum. On its complete twelve spinor/color coordinates,
the original normalized partition and full two-source matrix are

\[
\begin{aligned}
\int d_C\lambda\,e^{-S_f}
&=(r+w)^2(r+3w)^2(r+2)^2,\\
\int d_C\lambda\,e^{-S_f}\,\chi_a\chi_b
&=w^2(2-w)^2(r+w)^3(r+3w)(r+2)
 [\gamma_1\gamma_2 C^{-1}(\gamma_1\gamma_2)^T]_{ab}.
\end{aligned}
\tag{13}
\]

These are the companion cofactor formulas with the actual link
parameter retained. The displayed Clifford matrix equals \(C^{-1}\).
At fixed \(r=-1/2592\), differentiate with respect to the links and
then put \(w=1/7776\). The exact result is

\[
\boxed{
\partial_w\int d_C\lambda\,e^{-S_f}\,\chi_a\chi_b
=-\frac{24\,15551^2\,15549}{7776^8}(C^{-1})_{ab}.}
\tag{14}
\]

It is nonzero and invertible as a full four-spinor matrix. At that
point every two-gluino cofactor of the complete matrix vanishes, so
both differentiated-source terms in (3) vanish, independently of
the source-row coefficients. Hence the entire response (14) is the
four-gluino action contact:

\[
\boxed{
\int d_C\lambda\,e^{-S_f}\,\chi_a\chi_b
       \lambda^TC(\partial_wD_W)\lambda
=\frac{48\,15551^2\,15549}{7776^8}(C^{-1})_{ab}.}
\tag{15}
\]

The exact checker evaluates this last integral from all its ordered
four-variable Pfaffian coefficients, rather than identifying it only
by differentiating the closed formula (13).

The calculation is a statement about the full original lattice as
well. All remaining original characters are nonsingular at \(N=39\)
by the companion proof. Their complete normalized Berezin factor is
nonzero. The contribution of each other character to a two-source
coefficient contains the exceptional partition's second-order zero,
and thus has zero first derivative here. The first response of the
original spatially summed source and local probe is precisely (14),
multiplied by that nonzero remaining factor and by
\((-1)^t/N\). The latter is the exact original Fourier normalization:
the two fields contribute \(N^{-4}\), and the sink sum contributes
\(N^3\). No remaining character or physical field is dropped.

Equation (12) shows that at least one original marked-link action
contact is nonzero. It does not identify the curve derivative with
one link derivative. Since the full two-source matrix itself is zero,
the contact cannot be replaced configurationwise by a finite
matrix multiplier of that same two-source coefficient.

## 5. The centered readouts and both independent histories remain distinct

The exceptional phase in (14) obeys exactly

\[
\frac{(-1)^{t+1}-(-1)^{t-1}}2=0.
\tag{16}
\]

The electric clovers and \(T_0\) vanish on the entire link curve
(11), while \(S_0=\gamma_0\chi\). Consequently the first curve
derivative of both original centered \(s_i\) and both \(\tau_i\)
is zero at this background. The undifferentiated current matrix has
the nonzero response (14), but its exceptional centered contribution
vanishes. It is therefore not a nonzero physical numerator contact
or an obstruction to an integrated tuning theorem.

For the original two-history product, each Haar derivative acts on
only its own history. For example,

\[
\begin{aligned}
X^U_{e,j}\big[
 \widehat s_2(U)\widehat\tau_1(V)
-\widehat s_1(U)\widehat\tau_2(V)\big]
={}&(X_{e,j}\widehat s_2)(U)\widehat\tau_1(V)\\
&-(X_{e,j}\widehat s_1)(U)\widehat\tau_2(V).
\end{aligned}
\tag{17}
\]

Every differentiated factor on the right contains its full version of
(3). Its four-gluino term remains in that history, while the other
history keeps its complete two-gluino coefficient. This is a complete
six-gluino product across two independent integrations. It is not a
six-gluino coefficient in one identified background. The two Wilson
weights, partitions and source orders remain independent. An identical
statement holds for \(\widehat\delta\).

The nonzero action contact (15) excludes one premature local
replacement in (4); it does not exclude a cancellation after the
complete signed Haar integrations or a correctly established
same-current representation. The remaining physics is still the
signed combination in (10), or another direct estimate of
\(N|P/\widehat\delta|\) at actual regular original-cap masses.
No such estimate, endpoint sign, or admissible sequence is obtained
here. The inherited conditional selector is not used as an existence
theorem. New completion credit is zero.

## Verification and provenance

The read-only checker has one primary source-differentiation group.
It verifies the complete two-variable polynomial differential identity
for arbitrary bare mass and link-curve parameter, including nonsingular
points, before evaluating the lower-cap contact. It retains all 66
two-variable coefficients, all 495 four-variable coefficients and every
ordered contact needed by all four source outputs, the original
\(\operatorname{Pf}(C)\) normalization, the curve's exact link tangent,
the full period normalization, centered-time cancellation, and the
independent-history product rule. The complete kernel construction
is a pinned companion input. The original Ward, inside-clover,
current recurrence and first-order form sources are pinned separately.
No physical Haar integral or physical mass search is evaluated.

The immutable sources in [source_registry.json](source_registry.json)
are the original [current and Ward identity][ward], original
[physical condition][condition], complete [inside-clover identity][inside],
complete [recurrence and determinant][recurrence], and the actual
[same-current first-order forms][forms]. The companion source-active
kernel and its checker have separate byte bindings and are not presented
as files already contained in the earlier immutable input commit.

[kernel]: ../source/complete_source_active_negative_kernel.md
[ward]: ../../b08_bv_exact_center_20261129/haar/inputs/current_and_ward.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[inside]: ../../b08_bv_signed_overlap_20261201/source/complete_inside_clover_source_identity.md
[recurrence]: ../../b08_bv_signed_overlap_20261201/mass/complete_current_recurrence_and_determinant.md
[forms]: ../../b08_bv_current_defect_20261201/transport/complete_current_first_order_forms.md
