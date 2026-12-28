# Joint conditional Haar pairing of the actual ordered errors

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/conditional_haar_block`.
The interior-star block and its use to center the charged factors were
proposed by the coordinating `/root` agent.
Task `cliff40-15`, original Wilson–Majorana B08.3.
Input PR 220, `75d13e5d1a19dd5830762c0c648e2f8fa5a73e82`,
tree `ba328d444276770825d98f8260fb210a4b04d7ca`.
The independent mass and QME lanes are neither imported nor modified.

This note proves a joint connected representation at the original
physical cut. Its auxiliary integration is over ordinary gauge Haar
variables. The **complete ordered fermion density and both sources
remain inside the signed integrand**. An interior-star choice makes
the disconnected products of the bare charged factors exactly zero.
The remaining connected integral is not shown to be small relative
to the complete current.

The source matching, inverse-free contact move, spatial transpose and
selected-bond integration are inputs [1–3], not repeated results.
No gauge-orbit identity is used as a bound on the linked source.

## 1. A joint block in the original four-dimensional integral

Retain the complete original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\tag{1}
\]

The block consists of every original link incident on any site of
the two complete marked slices at times 0 and t, together with every
temporal link of the column at spatial position 0. The column runs
around the entire thermal circle, through both arcs. Links not in this
block are fixed during the conditional integration and integrated
afterwards. All fermion variables remain in the full Berezin integral.
In particular the fermion matrix is always the original four-dimensional
`D_W(m)`, with its antiperiodic seam and all hopping terms.

This block is connected. Every site of either marked slice is an
interior vertex: **all** links incident on that vertex are in the block.
The two slice stars contribute `10 N^3` different links. The temporal
column already has four of its N links in those stars. Thus the number
of block links is exactly

\[
10N^3+N-4.
\tag{2}
\]

There are `6 N^3` purely spatial plaquettes touching the block and
`12 N^3` temporal-spatial plaquettes in the four adjacent temporal
slabs. At each of the other `N-4` column links, two plaquettes in each
of the three spatial directions touch the column. Hence the exact
number of Wilson plaquettes touching the block is

\[
18N^3+6N-24.
\tag{3}
\]

All these plaquettes, including every plaquette crossing the exterior,
are retained. For compactness of the displayed integrals we retain the
**entire** original Wilson factor

\[
\exp\!\left[-\beta\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right].
\tag{4}
\]

At fixed exterior, plaquettes wholly outside the block supply a
positive constant to (4). Its conditional integral is strictly
positive. No conditional current, Pfaffian or source expectation is
ever a denominator. The identities below are first written after
multiplication by the positive integral of (4), so that the connected
identity itself is division-free.

The common middle frame is the original one, before any temporal gauge
choice:

\[
\begin{aligned}
U_e&=U_0(x,t-1)^{-1}U_i(x,t-1)U_0(x+e_i,t-1),\\
W_e&=U_i(x,t),\\
V_e&=U_0(x,t)U_i(x,t+1)U_0(x+e_i,t)^{-1}.
\end{aligned}
\tag{5}
\]

The analogous expressions are used at the opposite marked slice.
The temporal column is not set to the identity. All outside temporal
histories and the final holonomy remain in the exterior and subsequent
sewing. Conditioning on a block is not deletion of the other links on
either arc.

## 2. Exact centering at an interior endpoint

Make an arbitrary original gauge change at an interior marked vertex
x. All its incident links are integration variables, so this is a
change of variables at fixed exterior. Every Wilson plaquette trace
and product Haar measure is unchanged. The three paths in (5) all
have the same initial and final vertices in the middle frame.
Consequently a rotation at their initial vertex acts on all three on
the left, while a rotation at their final vertex acts on all three on
the right. In particular

\[
\begin{aligned}
\int_{\mathrm{block}}dU_{\mathrm{block}}\,
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
 (W_l-U_l)&=0,\\
\int_{\mathrm{block}}dU_{\mathrm{block}}\,
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
 (W_l^{-1}-V_l^{-1})&=0.
\end{aligned}
\tag{6}
\]

For these two identities it suffices to use the central gauge element
`-I` at one endpoint: each integrand changes sign and the measure does
not. The endpoints are different on the original lattices in (1).
Keeping the temporal links in (5) is necessary for this argument.

The traceless part of a based linked coefficient transforms by the
full adjoint action at its base vertex. Its conditional integral
therefore commutes with every SU(2) matrix and has zero trace, hence
vanishes. Explicitly, for every original color j,

\[
\begin{aligned}
&\int_{\mathrm{block}}dU_{\mathrm{block}}\,
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]=0,\\
&\int_{\mathrm{block}}dU_{\mathrm{block}}\,
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
 F_{il}^{,j}(x)=0.
\end{aligned}
\tag{7}
\]

Here `e=(x,i)` and `b=(x-e_i,i)` are the inherited outgoing and
incoming bonds; a repeated source-spinor subscript b below retains
its distinct original meaning. The same statement holds for the
whole covariantly transported coefficient, its scalar Wilson stencil,
its covariant divergence and its covariant curl in [1, equation (3)].
Each of those complete coefficients is still adjoint at its retained
base vertex. All four original magnetic clover leaves are included.

Equations (6)–(7) concern the **bare charged coefficient only**. Its
contraction with the fermion density and the sources need not vanish.
Neither the complete signed source nor a current-inserted law has
been declared positive. In particular (7) is not a pure Gauss
cancellation of the whole linked mark.

## 3. Division-free identity for the two exact cut-transport errors

Use the inherited notation `mathcal O` of [1, equation (9)] literally.
For its forward transported term it is the following auxiliary-matrix
coefficient with the original central gluino:

\[
\begin{aligned}
\mathcal O={}&\left\{
 (U_{x+e_l,i}-W_{x+e_l,i})
 (V_{x+e_l,i}^{-1}-W_{x+e_l,i}^{-1})\right.\\[-1mm]
&\left.\qquad-
 (U_{x+e_l-e_i,i}^{-1}-W_{x+e_l-e_i,i}^{-1})
 (V_{x+e_l-e_i,i}-W_{x+e_l-e_i,i})
 \right\}\lambda_b^j(x).
\end{aligned}
\tag{8}
\]

The gluino stays at x. A prime on an expression in the following
identities means that every block link has been replaced by a second
independent copy at the **same exterior**. The fermion algebra is the
same in both terms; a prime is not a second fermion species. In
particular the primed source includes the primed opposite current
and the complete primed `D_W(m)`.

Undoing the original source-bearing sewing [4] expresses the payload
of each error through

\[
 e^{-\lambda^TC D_W(m)\lambda/2}\,\mathcal O
 \sum_y\chi(0,y)^T.
\tag{9}
\]

The entire opposite spatial sum is retained before conditioning.
There is no use of translation invariance at fixed exterior. The
original spinor readout is applied after the full integral, just as
in [2–4]. In particular no scalar Clifford trace is substituted for
the four original output spinors.

The two ordered errors in [1, equation (9)] have, at fixed full
histories and before their original auxiliary trace, the respective
matrix factors

\[
\begin{aligned}
&(W_l-U_l)
 e^{-\lambda^TC D_W(m)\lambda/2}\mathcal O
 \sum_y\chi(0,y)^T W_l^{-1},\\
&U_l e^{-\lambda^TC D_W(m)\lambda/2}\mathcal O
 \sum_y\chi(0,y)^T(W_l^{-1}-V_l^{-1}).
\end{aligned}
\tag{10}
\]

This follows from the literal kernel differences
`[K,U_l](U,W)=K(U,W)(W_l-U_l)` and
`[U_l^{-1},K](W,V)=(W_l^{-1}-V_l^{-1})K(W,V)`.
Only auxiliary link matrices are moved past scalar Grassmann
coefficients at **fixed histories**. No link is moved through an
integrated transfer or a thermal arc. Upon sewing, the outer
`(vF_m^can)^(1/2)`, both K factors, the intermediate
`vF_m^can[mathcal O]` and the two arcs occupy exactly their positions
in [1, equation (9)].

The exact sum of the conditional integrals in (10), multiplied by
the strictly positive integral of (4), is

\[
\begin{aligned}
&\left(\int_{\mathrm{block}}dU_{\mathrm{block}}
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}\right)
 \int_{\mathrm{block}}dU_{\mathrm{block}}
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
 \int d_C\lambda\,\Bigl\{\\
&\quad (W_l-U_l)e^{-\lambda^TC D_W(m)\lambda/2}
 \mathcal O\sum_y\chi(0,y)^T W_l^{-1}\\
&\quad+U_l e^{-\lambda^TC D_W(m)\lambda/2}
 \mathcal O\sum_y\chi(0,y)^T(W_l^{-1}-V_l^{-1})\Bigr\}\\[1mm]
&=\frac12\int_{\mathrm{block}}dU_{\mathrm{block}}
 \int_{\mathrm{block}}dU'_{\mathrm{block}}
 e^{-\beta\sum_p(2-\operatorname{tr}_{\mathbf2}U_p/2
                        -\operatorname{tr}_{\mathbf2}U'_p/2)}
 \int d_C\lambda\,\Bigl\{\\
&\quad\bigl[(W_l-U_l)-(W'_l-U'_l)\bigr]
 \Bigl[e^{-\lambda^TC D_W(m)\lambda/2}\mathcal O
             \sum_y\chi(0,y)^T W_l^{-1}\\
&\hspace{56mm}-e^{-\lambda^TC D'_W(m)\lambda/2}\mathcal O'
             \sum_y\chi'(0,y)^T(W'_l)^{-1}\Bigr]\\
&\quad+\Bigl[U_l e^{-\lambda^TC D_W(m)\lambda/2}\mathcal O
             \sum_y\chi(0,y)^T
       -U'_l e^{-\lambda^TC D'_W(m)\lambda/2}\mathcal O'
             \sum_y\chi'(0,y)^T\Bigr]\\
&\hspace{28mm}\times
 \bigl[(W_l^{-1}-V_l^{-1})-((W'_l)^{-1}-(V'_l)^{-1})\bigr]
 \Bigr\}.
\end{aligned}
\tag{11}
\]

Proof: expand both products on the right. The two equal-copy terms
give the left side. The two cross-copy terms in the first product
are the product of the conditional mean of `W_l-U_l` with the
conditional mean of its entire right payload. The cross-copy terms
in the second product are the mean of its entire left payload times
the mean of `W_l^{-1}-V_l^{-1}`. Both vanish by (6), in exactly the
displayed orders. No interchange of the two payloads occurs. No
product of two signed Pfaffians has been introduced: every term in
the expansion has one complete fermion exponential and the original
two-current source in its unchanged odd order.

Without the interior-star condition, these two disconnected products
must be added to the right of (11). Equation (6), not an assumption
about a signed conditional mean, is what removes them here.

Use this same block and these same two copies for the backward
transports and for the opposite source placement. The original
relative signs, covariant endpoint sum and difference, Wilson
stencil, divergence, curl and magnetic face transports in [1] are
then summed **before** any estimate or original spinor readout.
This procedure retains both orientations, both Majorana orders,
both arcs and electric–magnetic interference. It is a joint
conditional identity, not an independent estimate for each column.

## 4. The entire linked source also has a signed connected form

For clarity the whole source in [2, equation (7a)], before its
unchanged source map, is

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_{x,i<l,j}(\gamma_i\gamma_l)_{ab}F_{il}^{,j}(x)\lambda_b^j(x)\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]
 \lambda_b^j(x).
\end{aligned}
\tag{12}
\]

The magnetic normalization is the original
`chi^B=sum_(i<l,j) gamma_i gamma_l F_il^j lambda^j` [5].
At fixed x, j and original spinor indices a,b, group its entire
magnetic-plus-linked coefficient before using (7). Its positive
gauge conditional mean is zero. The complete connected identity,
with exactly one central gluino in each payload, is

\[
\begin{aligned}
&\left(\int_{\mathrm{block}}dU_{\mathrm{block}}
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}\right)
 \int_{\mathrm{block}}dU_{\mathrm{block}}
 \int d_C\lambda\,e^{-S_{\mathrm{total}}}
 \sum_{x,j,b}\Biggl[\\
&\quad\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_{i<l}(\gamma_i\gamma_l)_{ab}F_{il}^{,j}(x)
 -\frac12\sum_i(\gamma_0\gamma_i)_{ab}
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]
 \Biggr]\lambda_b^j(x)\sum_y\chi(0,y)^T\\
&=\frac12\int_{\mathrm{block}}dU_{\mathrm{block}}
 \int_{\mathrm{block}}dU'_{\mathrm{block}}
 e^{-\beta\sum_p(2-\operatorname{tr}_{\mathbf2}U_p/2
                        -\operatorname{tr}_{\mathbf2}U'_p/2)}
 \int d_C\lambda\,\sum_{x,j,b}\Biggl[\\
&\quad\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_{i<l}(\gamma_i\gamma_l)_{ab}
          \bigl(F_{il}^{,j}(x)-(F'_{il})^{j}(x)\bigr)\\
&\quad-\frac12\sum_i(\gamma_0\gamma_i)_{ab}
 \operatorname{tr}_{\mathbf2}\!\Biggl[T_j\Bigl\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\\
&\hspace{40mm}
 -(U'_e-W'_e)((V'_e)^{-1}-(W'_e)^{-1})
 +((U'_b)^{-1}-(W'_b)^{-1})(V'_b-W'_b)
 \Bigr\}\Biggr]\Biggr]\\
&\quad\times\Bigl[
 e^{-\lambda^TC D_W(m)\lambda/2}\lambda_b^j(x)
                  \sum_y\chi(0,y)^T
 -e^{-\lambda^TC D'_W(m)\lambda/2}\lambda_b^j(x)
                  \sum_y\chi'(0,y)^T\Bigr].
\end{aligned}
\tag{13}
\]

The two-copy difference in the first bracket is the whole **bosonic**
magnetic-plus-linked coefficient. The second bracket alone contains
the central gluino; there is no extra gluino in the first bracket.
The original sum over x,j,b, the full output a, and the original
spinor readout are retained.
This is a direct application to the complete physical mark; it does
not replace the mark by a gauge-only observable. The derivative and
magnetic-complement form in [1, equation (3)] admits the same
substitution because each complete coefficient listed in (7) is
adjoint at its base. The temporal boundary rows and both density
contacts are included through their inherited exact recombination.

At each fixed exterior, divide the two-copy right side by the strictly
positive conditional integral of (4). **Then integrate this quotient
over the exterior.** This conditional gauge normalizer depends on the
exterior and is not taken outside that integration. The result, with
the original sewing, is the original signed thermal pairing. Its
comparison denominator is unchanged:

\[
N^3Z_Nc_2(t)
=\sum_a\left\|
 T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
 T^{(N-t-2)/2}\right\|_2^2>0.
\tag{14}
\]

Neither an integral of the square of an unsewn conditional source
nor a product of independently conditioned arcs is identified with
(14). The complete opposite current in (9) and (13) is precisely
what preserves the interference in this normalization.

## 5. Exterior response, including every normalization and density term

An exterior derivative is an original left or right Haar derivative
`L_f` on a link outside the block; the formula below is written for
the left derivative. It differentiates the fixed exterior shared by
both block copies. The derivative of the full fermionic payload is
exactly

\[
\begin{aligned}
&L_f\left[e^{-\lambda^TC D_W(m)\lambda/2}\mathcal O
                    \sum_y\chi(0,y)^T\right]\\
&=e^{-\lambda^TC D_W(m)\lambda/2}\Biggl[
 (L_f\mathcal O)\sum_y\chi(0,y)^T
 +\mathcal O\sum_y(L_f\chi(0,y))^T\\
&\hspace{35mm}
 -\frac12\mathcal O\sum_y\chi(0,y)^T
             \lambda^TC(L_fD_W(m))\lambda\Biggr].
\end{aligned}
\tag{15}
\]

The last term is the complete four-gluino source after the opposite
current is included. It contains both hopping orientations of the
original Wilson matrix, all sites and the temporal seam. No inverse
of a fermion matrix or density is taken. In a coherent presentation,
(15) means differentiating the complete source map and both of its
original orders, not only its numerical curvature coefficient.

The division-free normalized-response identity is

\[
\begin{aligned}
&\left(\int_{\mathrm{block}}dU_{\mathrm{block}}
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}\right)
 L_f\left(\int_{\mathrm{block}}dU_{\mathrm{block}}
 \int d_C\lambda\,e^{-S_{\mathrm{total}}}
                    \mathcal O\sum_y\chi(0,y)^T\right)\\
&-\left(\int_{\mathrm{block}}dU_{\mathrm{block}}
 \int d_C\lambda\,e^{-S_{\mathrm{total}}}
                    \mathcal O\sum_y\chi(0,y)^T\right)
 L_f\left(\int_{\mathrm{block}}dU_{\mathrm{block}}
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}\right)\\
&=\left(\int_{\mathrm{block}}dU_{\mathrm{block}}
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}\right)
 \int_{\mathrm{block}}dU_{\mathrm{block}}
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
 \int d_C\lambda\,
 L_f\left[e^{-\lambda^TC D_W(m)\lambda/2}\mathcal O
                    \sum_y\chi(0,y)^T\right]\\
&\quad-\frac12\int_{\mathrm{block}}dU_{\mathrm{block}}
 \int_{\mathrm{block}}dU'_{\mathrm{block}}
 e^{-\beta\sum_p(2-\operatorname{tr}_{\mathbf2}U_p/2
                        -\operatorname{tr}_{\mathbf2}U'_p/2)}
 \int d_C\lambda\,\Bigl[
 e^{-\lambda^TC D_W(m)\lambda/2}\mathcal O\sum_y\chi(0,y)^T\\
&\hspace{39mm}
 -e^{-\lambda^TC D'_W(m)\lambda/2}\mathcal O'
                              \sum_y\chi'(0,y)^T\Bigr]
 \beta L_f\sum_p\frac{
       \operatorname{tr}_{\mathbf2}U'_p-
       \operatorname{tr}_{\mathbf2}U_p}{2}.
\end{aligned}
\tag{16}
\]

Here `S_total` is the original full action,

\[
S_{\mathrm{total}}
=\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)
 +\tfrac12\lambda^TC D_W(m)\lambda.
\tag{17}
\]

To prove (16), differentiate the two unnormalized integrals on its
left. The derivative of (4) is minus its original Wilson force times
(4). The resulting subtraction of the two products is exactly the
two-copy covariance in the last three lines, by expansion. Its
fermionic derivative is exactly (15). All exterior-only plaquettes
cancel in the difference of scores, while every plaquette touching
both the block and f remains. Thus conditional normalization and
the induced exterior boundary force are both present.

For an exterior f, the local gauge rotation at an interior source
vertex commutes with `L_f`. The Wilson score is invariant at that
vertex. Accordingly the bare charged mean, the mean of its exterior
derivative and its product with this score each vanish separately.
This observation does **not** remove the last term of (16) for the
contracted source. Nor does it apply without further analysis to an
internal Haar derivative whose generator index also transforms.

After the outer integration, the complete conditional mean-force
contribution and the covariance in (16) recombine into the exact
original Ward identity

\[
\begin{aligned}
0=\int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
\Biggl[&(L_f\mathcal O)\sum_y\chi(0,y)^T
       +\mathcal O\sum_y(L_f\chi(0,y))^T\\
&-\mathcal O\sum_y\chi(0,y)^T
 \left\{\beta L_f\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)
       +\frac12\lambda^TC(L_fD_W(m))\lambda\right\}\Biggr].
\end{aligned}
\tag{18}
\]

In applying (15)–(18) to (10), the derivative acts on the **entire**
displayed ordered product, including its bare endpoint matrices.
Likewise it acts on the whole covariant stencil in [1, equation (3)].
A source derivative supported at one cut cannot be transferred to
the disjoint opposite source without the intervening density and
the four-gluino term in (15).

## 6. A native-source Haar differential identity

There is also an exact identity for the actual whole linked
polynomial (12), rather than for an unrelated Haar insertion.
Hold the three-time boundary links U,V fixed and sum the ordinary
Haar Laplacians over **all central spatial** links W. These Laplacians
act only on the displayed bare Grassmann source, at fixed gluino.
They do not act on `vF_m^can[source]` or on a sewn transfer product.
The density is differentiated only in the integration by parts below.
With the
original `T_k=-i sigma_k/2`, direct differentiation gives

\[
\begin{aligned}
L_{e,W}^k[(U_e-W_e)(V_e^{-1}-W_e^{-1})]
 &=U_eW_e^{-1}T_k-T_kW_eV_e^{-1},\\
\sum_k(L_{e,W}^k)^2[(U_e-W_e)(V_e^{-1}-W_e^{-1})]
 &=\frac34(U_eW_e^{-1}+W_eV_e^{-1}),\\
L_{b,W}^k[(U_b^{-1}-W_b^{-1})(V_b-W_b)]
 &=-U_b^{-1}T_kW_b+W_b^{-1}T_kV_b,\\
\sum_k(L_{b,W}^k)^2[(U_b^{-1}-W_b^{-1})(V_b-W_b)]
 &=\frac34(U_b^{-1}W_b+W_b^{-1}V_b).
\end{aligned}
\tag{19}
\]

The outgoing inverse traces obey
`tr(T_j U_e W_e^{-1})=-tr(T_j W_e U_e^{-1})` and the analogous
identity for `W_e V_e^{-1}`. The actual electric coefficient is
[3, equation (10)]

\[
-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left(
 W_eU_e^{-1}+V_eW_e^{-1}+U_b^{-1}W_b+W_b^{-1}V_b
 \right)\right]\lambda_b^j(x).
\tag{20}
\]

Every magnetic clover path has four distinct central spatial links,
and each fundamental link contributes Casimir `-3/4`. Equations
(19)–(20) therefore give, on the **whole expression (12)**,

\[
\sum_{e\text{ central spatial},k}(L_{e,W}^k)^2
 \left[\text{the complete two lines of (12)}\right]_a
 =-\frac34\sum_x\chi_a^E(x)
  -3\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
     \sum_x\chi_a^B(x).
\tag{21}
\]

No spinor output is contracted away in (21). This is an identity of
the original Grassmann polynomial, not a claim about its norm.
To retain its physical content, multiply it by the complete opposite
current, by `e^{-S_total}`, and integrate. The supports are disjoint
at the separations in (1), so the central spatial derivative of the
opposite current is zero. Haar integration by parts once gives

\[
\begin{aligned}
&\int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
 \left[-\frac34\sum_x\chi_a^E(x)
 -3\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
                         \sum_x\chi_a^B(x)\right]
 \sum_y\chi(0,y)^T\\
&=\int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
 \sum_{e\text{ central spatial},k}
 L_{e,W}^k\left[\text{the complete two lines of (12)}\right]_a
 \sum_y\chi(0,y)^T\\
&\hspace{25mm}\times\left\{
 \beta L_{e,W}^k\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)
 +\frac12\lambda^TC(L_{e,W}^kD_W(m))\lambda
 \right\}.
\end{aligned}
\tag{22}
\]

The central derivative in (22) differentiates the entire coefficient
in (12), including all magnetic leaves; (19) displays its linked
part. The full force includes both adjacent temporal slabs, every
spatial plaquette incident on the bond, and the complete fermionic
response. The latter produces precisely the additional two fermions
in the signed four-gluino pairing. The inverse-free source map then
places (22) at the original cut with all original density orders.

The long rectangle `U_e V_e^{-1}` is constant under these central
spatial derivatives. Thus (21) does not invert to a small linked
source: a nontrivial part of its coefficient lies in this central
Haar kernel. The right side of (22) is itself a complete signed
force/source pairing. Discarding it, treating it as positive, or
dividing by a conditional signed mean would not be a valid estimate.

## 7. Full original-link response of the actual linked pairing

The full four-dimensional Haar Laplacian gives a second, different
native-source identity after **all** exterior integrations. The
six-link outgoing and incoming long paths are, in their original
orders [3],

\[
(+0,+i,-0,-0,-i,+0),\qquad
(-0,-i,+0,+0,+i,-0).
\tag{23}
\]

Each path contains six distinct original links. Every adjacent
electric leaf and every magnetic clover leaf contains four distinct
original links. Thus the full Haar eigenvalues on those ordered
matrix products are respectively `-9/2` and `-3`. There are no
cross terms on a single loop because each link occurs once. The
opposite full current has eigenvalue `-3`; its link support is
disjoint from the whole linked source at the separations (1).

The two long paths in (23) include spatial links on slices `t-1`
and `t+1` that need not belong to the conditional block. Hence this
argument uses the **full original-link Laplacian**, not the block
Laplacian or the central-slice Laplacian in (21). Equations (16)–(18)
retain the exterior responses if conditioning is done first.

The original whole linked source is the sum of its adjacent electric
current, its magnetic complement and the positive one-half long
coefficient [2, equations (7)–(7b); 3, equations (10)–(11)]. Applying
the just computed eigenvalues gives

\[
\begin{aligned}
&\sum_{e\text{ all original links},k}(L_e^k)^2
 \left\{\left[\text{the complete two lines of (12)}\right]_a
                \sum_y\chi(0,y)^T\right\}\\
&=-\frac{15}{2}
 \left[\text{the complete two lines of (12)}\right]_a
                 \sum_y\chi(0,y)^T\\
&\quad+\frac32\left[
 \sum_x\chi_a^E(x)
 +\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
             \sum_x\chi_a^B(x)\right]
                 \sum_y\chi(0,y)^T.
\end{aligned}
\tag{24}
\]

For the coefficient of the adjacent and magnetic terms the right
side gives `-15/2+3/2=-6`; for the long term it gives `-15/2`.
These equal the sums `-3-3` and `-9/2-3` from the two disjoint
source supports. This checks every relative factor in (24).

Multiply (24) by the full action weight (17), integrate, and apply
the original spinor readout `ell_2(G)=tr(C gamma_0 G)` [3,5].
Haar integration by parts once gives the following exact same-cut
signed residual:

\[
\begin{aligned}
&\ell_2\!\left(\int dU\int d_C\lambda\,
 e^{-S_{\mathrm{total}}}
 \left[\text{the complete two lines of (12)}\right]
                         \sum_y\chi(0,y)^T\right)\\
&=-\frac{2}{15}\Biggl[\ell_2\!\left(
 \int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
 \sum_{e\text{ all original links},k}
 L_e^k\!\left\{
 \left[\text{the complete two lines of (12)}\right]
                         \sum_y\chi(0,y)^T\right\}
 \left\{\beta L_e^k\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)
 +\frac12\lambda^TC(L_e^kD_W(m))\lambda\right\}\right)\\
&\hspace{19mm}+\frac32\frac{I_2(\beta)}{I_1(\beta)}
 \ell_2\!\left(\int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
      \sum_x\chi^B(x)\sum_y\chi(0,y)^T\right)
 -\frac32N^3Z_Nc_2(t)\Biggr].
\end{aligned}
\tag{25}
\]

Here the timeslice of x in (12), (24) and (25) is t. The equality
between the full two-spatial-sum current readout and `N^3 Z_N c_2(t)`
uses translation only in the **fully integrated** original measure,
followed by the unchanged source-bearing sewing. It is not an
identity conditioned on the exterior.

The derivative in the first term of (25) has its full product rule:

\[
\begin{aligned}
&L_e^k\!\left\{
 \left[\text{the complete two lines of (12)}\right]
                        \sum_y\chi(0,y)^T\right\}\\
&=\left(L_e^k\left[\text{the complete two lines of (12)}\right]\right)
                        \sum_y\chi(0,y)^T
 +\left[\text{the complete two lines of (12)}\right]
                        \sum_y(L_e^k\chi(0,y))^T.
\end{aligned}
\tag{26}
\]

Both source placements are differentiated, in the same original odd
order. The fermionic force in (25) adds the full four-gluino terms.
Electric–magnetic interference remains in each opposite current and
in the magnetic mixed term. No assertion is made that the force
residual in brackets has a sign or is small. Equation (25), divided
by the actual positive denominator (14), identifies exactly which
joint force/current cancellation would suffice to control the linked
term at `beta_N`. It does not prove that cancellation. In particular
the coefficient `1/5` obtained by expanding its last term is not a
relative bound on the entire linked source.

## 8. Quantitative consequence and remaining estimate

Equations (11), (13), (16), (22) and (25) are exact at the prescribed
`beta_N=4 log N`, not averages over a coupling window. The centering
is uniform in the exterior and does not require conditional
one-bond domination. No smallness uniform in N follows from it.

The block is not of bounded size: (2) grows with the volume.
Even an auxiliary comparison with the product Haar spectral gap
would depend on the oscillation of the gauge action across all
(3) plaquettes. Such a positive gauge-only comparison does not
control the complete signed fermionic difference in (11) or (13)
relative to (14). Applying absolute norms to those differences also
does not identify their resulting integrals with (14). The
quantitative comparison note in this packet treats this remaining
sewing issue separately.

The first missing estimate is a signed bound on the **exterior-integrated
sum** of (11) and all its original source/derivative/magnetic companions,
or equivalently on the connected whole-source form (12)–(13), divided
by (14). The normalization response (16), both source orders and the
force/density terms (22) must remain in such a comparison.
This note proves neither that bound nor a new original scored leaf.
The reviewed score remains `1011/25=40.44`; the ledger and acceptance
criteria are unchanged. No full interacting `N=36` integral was run.

## Sources

All files are read at the PR 220 input above; inherited source pins
are retained in the packet registry.

1. `b08_joint_density_20261129/comparison/transported_linked_coefficient.md`,
   equations (3)–(5), (9), and its companion
   `ward/joint_density_contact_ward.md`.
2. `b08_multibond_linked_20261129/transfer/whole_linked_two_step_transfer.md`,
   equations (7a)–(7e), with
   `ward/full_slice_plaquette_circulation.md`.
3. `b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md`,
   equations (8)–(11), and
   `b08_native_transport_20261129/physical/native_signed_force_pairing.md`.
4. `b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md`.
5. `b08_ordered_current_20261129/physical/inputs/original_condition.md`
   and `current_and_ward.md`, for the unchanged original current and clover.
6. `b08_connected_ward_20261129/entropy/actual_signed_current_functional.md`.
7. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`.
