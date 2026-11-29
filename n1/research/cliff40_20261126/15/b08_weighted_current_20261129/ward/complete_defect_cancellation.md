# Complete gauge-force cancellation in the original Ward defect

29 November 2026, UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/ward_cancellation`.
Task `cliff40-15`, Issue 149, original Wilson--Majorana B08.3.
Immutable input: `b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

The complete point-split cubic and the gauge-force part of the original
defect cancel after full integration, with an explicit gauge-source
contact left at overlapping support. For the prescribed separated
probe, that contact is exactly zero. This permits the *combined* defect
to be treated without bounding those two pieces separately. Applying
the complete fermion equation afterwards recovers the original Ward
equation; it does not establish a new physical numerator sign or a
small mass residual. The distinction is essential.

## 1. The full endpoint derivative and its measure divergence

Use the original Haar derivative, gluino, charge conjugation matrix,
Wilson matrix, curvatures and source ordering of [1]. For each original
site, direction and adjoint color the derivative occurring in its
point-split cubic is

\[
X_{(x,\mu),j}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
 X_{(x-\mu,\mu),k}.
\tag{1}
\]

The second term is the full right-invariant derivative on the incoming
link, since its action on that link is

\[
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}U_{x-\mu,\mu}
=U_{x-\mu,\mu}T_j.
\tag{2}
\]

Its Haar divergence vanishes. In the displayed original left frame
this means

\[
\sum_kX_{(x-\mu,\mu),k}
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}=0.
\tag{3}
\]

Thus integration by parts with (1) includes the derivative of its
transported coefficient; that derivative has the exact zero (3).
It is not treated as a frozen coefficient. The outgoing derivative
has zero divergence separately.

For any complete original finite source polynomial \(\mathcal O\),
with its stated ordering, Haar integration by parts gives

\[
\begin{aligned}
&\left\langle
\lambda_x^j
\left[X_{(x,\mu),j}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}\right]\mathcal O
\right\rangle\\
&=\left\langle
\lambda_x^j\mathcal O\,
\frac1{g^2}
\left[X_{(x,\mu),j}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}\right]S_W
\right\rangle\\
&\quad+\frac12\left\langle
\lambda_x^j\left[\lambda^TC
\left(X_{(x,\mu),j}D_W
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}D_W\right)\lambda\right]
\mathcal O\right\rangle.
\end{aligned}
\tag{4}
\]

The action derivatives in the first term are even, so moving them
past \(\mathcal O\) introduces no Grassmann sign. The three original
gluinos in the last term keep the order of [1, equations (18)--(19)].
Equation (4) also holds before normalization. It is a finite
Berezin-polynomial identity integrated over the full compact gauge
space, including every physical Wilson-kernel stratum.

## 2. Exact cancellation of the complete point-split cubic

Multiply (4) by \(g^2\gamma_\mu/2\), sum over the original directions
and colors, and use the original
\(E_\mu^j=-\tfrac12[X_{(x,\mu),j}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}]S_W\). The result is

\[
\boxed{\begin{aligned}
&\left\langle\frac{g^2}{4}\sum_{\mu,j}
\gamma_\mu\lambda_x^j
\left[\lambda^TC
\left(X_{(x,\mu),j}D_W
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}D_W\right)\lambda\right]
\mathcal O\right\rangle\\
&=\left\langle\sum_{\mu,j}
\gamma_\mu E_\mu^j\lambda_x^j\mathcal O\right\rangle\\
&\quad+\frac{g^2}{2}\sum_{\mu,j}\gamma_\mu
\left\langle\lambda_x^j
\left[X_{(x,\mu),j}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}\right]\mathcal O\right\rangle.
\end{aligned}}
\tag{5}
\]

The left side is the *entire* original cubic. In particular, inserting
the full Fierz rewrite [3, equation (4)] in its place gives the same
identity. Its eight covariant neighbor differences are retained.
Neither the coincident Fierz identity nor a same-site replacement
has been used to discard a neighbor.

In the original defect,

\[
\begin{aligned}
-R_{\rm force}
&=\sum_{\nu,j}\gamma^\nu
 \left[\sum_\mu\nabla_\mu^cF_{\mu\nu}-E_\nu\right]^j
 \lambda^j,\\
B_0&=-R_{\rm product}-R_{\rm Bianchi}-R_{\rm force}
+\sum_j\gamma(F^j)(W\lambda)^j
+\text{the full cubic displayed in (5)}.
\end{aligned}
\tag{6}
\]

The force contribution \(-\sum\gamma^\nu E_\nu^j\lambda^j\)
in the first line of (6) cancels the first term on the right of
(5). Consequently the exact full insertion identity is

\[
\boxed{\begin{aligned}
\langle B_0(x)\mathcal O\rangle
={}&\left\langle\left[
-R_{\rm product}-R_{\rm Bianchi}
+\sum_{\nu,j}\gamma^\nu
  \left(\sum_\mu\nabla_\mu^cF_{\mu\nu}\right)^j\lambda^j
+\sum_j\gamma(F^j)(W\lambda)^j
\right](x)\mathcal O\right\rangle\\
&+\frac{g^2}{2}\sum_{\mu,j}\gamma_\mu
\left\langle\lambda_x^j
\left[X_{(x,\mu),j}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}\right]\mathcal O\right\rangle.
\end{aligned}}
\tag{7}
\]

The Wilson term, central product defect and clover Bianchi defect
remain. The contact differentiates every gauge-dependent row and
every transport in \(\mathcal O\). Equations (5)--(7) hold for all
four original spinor outputs simultaneously.

## 3. The complete contact formula after the fermion equation

The exact product and Clifford calculation in [1, equations
(10)--(12)] says that the insertion in square brackets in (7) is

\[
-\sum_\mu\partial_\mu^cS_\mu(x)
+\sum_j\gamma(F_x^j)(D_W\lambda)_x^j-m\chi(x).
\tag{8}
\]

Here \(D_W\) is the entire Wilson matrix. Applying its original full
Berezin equation [1, equation (13)] to (8) gives

\[
\boxed{\begin{aligned}
&\left\langle
\left[\sum_\mu\partial_\mu^cS_\mu+B_0+m\chi\right](x)
\mathcal O\right\rangle\\
&=\sum_j\left\langle
\gamma(F_x^j)C^{-1}
\frac{\partial^L\mathcal O}{\partial\lambda_x^j}
\right\rangle\\
&\quad+\frac{g^2}{2}\sum_{\mu,j}\gamma_\mu
\left\langle\lambda_x^j
\left[X_{(x,\mu),j}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{jk}
X_{(x-\mu,\mu),k}\right]\mathcal O\right\rangle.
\end{aligned}}
\tag{9}
\]

The left fermion derivative in (9) contains its complete graded
Leibniz sum. In particular no extra contraction of the coincident
three-gluino source is silently omitted: it was exactly the density
derivative in (4)--(5). No physical inverse has been introduced.

For the actual probe \(\mathcal O=\chi(0)^T\), the first contact in
(9) is explicitly

\[
\mathbf1_{x=0}\sum_j
\left\langle\gamma(F_x^j)C^{-1}
\gamma(F_0^j)^T\right\rangle.
\tag{10}
\]

The second contact remains the derivative of the complete four-leaf
clover at the origin. It can be nonzero at nearby support and cannot
be suppressed there. At the prescribed \(t=N/3\), \(3\mid N\),
\(N\ge36\), none of the links varied by (1) at time \(t\) occurs
in that probe. The gluino coordinate at time \(t\) is also distinct
from its coordinate at the origin. Both contacts in (9) are therefore
zero by their actual supports.

Every temporal Wilson hopping entry in (4)--(9) keeps its original
antiperiodic sign. A seam factor is an original constant coefficient
of that entry, so Haar differentiation retains it. The probe clover
continues periodically across the link seam; it is not replaced by a
clover contained in a smaller domain. The original localized spinor
parameter, rather than a globally constant spinor, gives the spatially
summed identity. Thus no thermal boundary term is discarded.

## 4. The surviving transverse physical expression

Sum the separated identity over the complete spatial slice and apply
each of the original functionals \(\ell_1,\ell_2\). This yields

\[
b_i=-s_i-mc_i\qquad(i=1,2).
\tag{11}
\]

With the original full-current identities from [2] and [5],

\[
s_1=\partial_0^cc_2-2\tau_1,
\qquad
s_2=\partial_0^cc_1-2\tau_2,
\tag{12}
\]

the *entire* transverse defect is exactly

\[
\boxed{
b_1\tau_2-b_2\tau_1
=-m(c_1\tau_2-c_2\tau_1)
+\tau_1\partial_0^cc_1-\tau_2\partial_0^cc_2.
}
\tag{13}
\]

This calculation combines the cubic, gauge force, product defect,
Bianchi defect and Wilson term before taking any absolute values.
It avoids their individually large norm bounds. It leaves the exact
signed electric/full-current response in the last two terms. For the
same physical integral and \(\delta\ne0\),

\[
\boxed{
\mathfrak m_N
=\frac{\tau_1\partial_0^cc_1-\tau_2\partial_0^cc_2}
 {c_1\tau_2-c_2\tau_1}.
}
\tag{14}
\]

Equations (11)--(14) are consequences of the already proved complete
Ward equation. They are not an independent sign theorem and cannot
be credited again as one. In particular (13) does not bound its last
two terms by a vanishing multiple of the denominator.

At the fixed endpoints \(m=\pm1/2592\), both original functions
\(\tau_1,\tau_2\) and both centered current responses still depend
on the full interacting measure. The running schedule
\(g_N^2=1/\log N\) does not attach an explicit small prefactor to
the last two terms in (13). Proving a controlled residual on that
schedule still requires actual masses in the original interval with

\[
c_1\tau_2-c_2\tau_1\ne0,
\qquad
N\frac{\left|\tau_1\partial_0^cc_1-
\tau_2\partial_0^cc_2\right|}
 {\left|c_1\tau_2-c_2\tau_1\right|}\longrightarrow0.
\tag{15}
\]

Neither (5) nor (7) supplies (15). They also cannot justify dropping
the differentiated density from a separate electric current norm:
their cancellation is with the gauge-force part of the *complete Ward
defect*, with the source contacts shown explicitly. This calculation
has obtained no endpoint sign, admissible mass sequence, or additional
scientific score credit.

## Inputs and validation scope

The five exact original repository paths and their Git-blob and SHA-256
hashes are listed in `source_registry.json`. Downloaded input copies
are only a local reading cache and need not be republished.

1. [Original current and Ward identity](../../b08_actual_admissibility_20261128/relative/sources/current_and_ward.md), equations (2), (8)--(13), (18)--(22):
   full action, exact divergence, original cubic and all-source Ward
   identity.
2. [Original physical mass condition](../../b08_physical_conditioning_20261128/inputs/original_condition.md), sections 1--3: the prescribed probe,
   original readouts, fixed mass interval and physical quotient.
3. [Complete point-split Fierz calculation](../../b08_current_transport_20261129/electric/complete_point_split_fierz.md), equations (1)--(4): complete
   Wilson derivative and the surviving full point-split cubic.
4. [Exact kinetic placement](../../b08_current_transport_20261129/exact_kinetic_placement.md): the complete transfer source
   placement. No source transport or thermal word is modified here.
5. [Physical current discrete Wronskian](../../b08_physical_conditioning_20261128/shape/inputs/physical_current_discrete_wronskian.md): the original
   current algebra used in (12).

The proof is the full Haar integration-by-parts calculation (4),
the exact force cancellation (5)--(7), and the full Berezin equation
in (9). No numerical physical integral is asserted. A finite symbolic
check may verify the displayed coefficient and determinant algebra;
it cannot establish the missing integrated sign or (15).

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ward_cancellation`.
