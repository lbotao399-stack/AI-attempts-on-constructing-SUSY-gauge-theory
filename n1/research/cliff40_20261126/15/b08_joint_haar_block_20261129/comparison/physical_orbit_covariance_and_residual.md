# Gauge-orbit covariance and the remaining physical force comparison

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/connected_current_estimate`.
Task `cliff40-15`, original Wilson–Majorana B08.3.
Input PR 220, `75d13e5d1a19dd5830762c0c648e2f8fa5a73e82`,
tree `ba328d444276770825d98f8260fb210a4b04d7ca`.
The independent mass and QME lanes are neither imported nor modified.

The companion conditional calculation [1] removes the disconnected
means of the actual bare open-path errors. This note computes what
their **full source covariance** does along the same gauge orbits.
It returns the original signed contraction with coefficient exactly
one. An explicit change of Haar variables separates those orbit
coordinates from the remaining loop dependence. The full original-link
Ward identity in [1] then specifies an equivalent force/current
cancellation at the actual physical denominator. That cancellation
has not been bounded here.

No assertion of impossibility follows. In particular, exact recovery
by an orbit covariance does not reject cancellations after the remaining
loop integrations. No finite fixture below is an asymptotic result or
a counterexample to the requested physical estimate.

## 1. The whole source and its unchanged cut

Keep

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\]

The entire linked source, in its original common middle frame, is

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_x\chi_a^B(x)\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]
 \lambda_b^j(x).
\end{aligned}
\tag{1}
\]

Here `e=(x,i)` and `b=(x-e_i,i)` are the original outgoing and
incoming bonds; a source-spinor subscript b keeps its separate original
meaning. The original magnetic current in (1) contains all four leaves
of each spatial clover. The source is mapped jointly with the full
fermion density, in both of its original Majorana orders. Its equality
to the transported derivative, density contacts and magnetic complement
is inherited from PR 220 [2].

The full source is paired with the complete opposite current, with
the two conjugate placements averaged by their original factor one
half. Throughout this note the comparison denominator is exactly

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{2}
\]

The two integer arc lengths in the corresponding trace are `t-2`
and `N-t-2`, including odd admitted periods. The magnetic source and
both electric–magnetic interference terms remain in (2).

## 2. Interior-star orbit averaging acts on the complete source

Use the single joint block in [1, Section 1]: every link incident on
either complete marked slice, and one entire temporal column joining
them through both arcs. At fixed exterior, its positive auxiliary
weight is the original Wilson weight. All Majorana variables, all
remaining links, and the complete original Wilson matrix are retained.

Let h and k denote two independent SU(2) gauge rotations of one
interior marked vertex x, each integrated with normalized Haar measure.
These are auxiliary integration variables, not additional physical
fields. All other vertex rotations are held fixed in the displayed
single-vertex calculation. The three paths U_l, W_l, V_l have the same
endpoints in the original middle frame. They therefore transform on
the left by h at their initial vertex. Their inverse paths transform
on the right by `h^{-1}`.

First perform the **complete** finite Berezin integral in a fixed
gauge history, leaving the original spinor readout open. A change of
fermion variables by the same adjoint gauge rotation has determinant
one. Gauge covariance of the full `D_W(m)`, including its temporal seam,
therefore gives the covariance of the complete source integral. This
argument uses neither `D_W(m)^{-1}` nor deletion of any Pfaffian minor.
In particular it applies on Dirac kernel strata and preserves the
four-gluino terms whenever the source has already been differentiated.

Use the inherited source `mathcal O` literally as in [2, equation (9)]
and [1, equation (8)]. Its gluino is at x and its complete matrix
coefficient is transported from `x+e_l`. After the auxiliary trace is
closed, the two exact errors are the original ordered sum

\[
\begin{aligned}
\sum_j\int d_C\lambda\,
 e^{-\lambda^TC D_W(m)\lambda/2}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
 &(W_l-U_l)\mathcal O W_l^{-1}\\
 &+U_l\mathcal O(W_l^{-1}-V_l^{-1})
\Bigr\}\Bigr]\sum_y\chi(0,y)^T.
\end{aligned}
\tag{3}
\]

The common Clifford factors and spatial stencil are then applied in
their inherited orders. Formula (3) is written before those linear
operations so that the two auxiliary matrix products are explicit.
The opposite source follows the original central gluino, exactly as
in the input. All of its spinor entries remain.

For the first term, move only the auxiliary color trace cyclically
after the complete Berezin integral. Its left open factor is `W_l-U_l`;
the entire right factor includes `mathcal O W_l^{-1}T_j` and the
opposite current. The complete sum over j in that right factor
transforms on the right by `h^{-1}`. The adjoint transformation of the
source at x is essential for this statement. The two factors in the
second term are the complete left factor containing `T_j U_l mathcal O`
and the right factor `W_l^{-1}-V_l^{-1}`. They transform on the left by
h and on the right by `h^{-1}`, respectively. No odd source is moved
through another odd source, through a transfer, or through a thermal
arc.

Normalized Haar measure gives

\[
\int dh\,h=0,\qquad \int dh\,h^{-1}=0,\qquad
\int dh\,\operatorname{tr}_{\mathbf2}
 \left[h(W_l-U_l)\mathcal O W_l^{-1}T_jh^{-1}\right]
=\operatorname{tr}_{\mathbf2}
 \left[(W_l-U_l)\mathcal O W_l^{-1}T_j\right].
\tag{4}
\]

The last formula simply uses trace invariance. Applying (4) to the
actual ordered products in (3) proves

\[
\begin{aligned}
&\frac12\int dh\int dk\sum_j\int d_C\lambda\,
 e^{-\lambda^TC D_W(m)\lambda/2}\,
\operatorname{tr}_{\mathbf2}\Bigl[\\
&\quad(h-k)(W_l-U_l)\mathcal O W_l^{-1}T_j
                                      (h^{-1}-k^{-1})\\
&\quad+(h-k)T_jU_l\mathcal O(W_l^{-1}-V_l^{-1})
                                      (h^{-1}-k^{-1})\Bigr]
                       \sum_y\chi(0,y)^T\\
&=\sum_j\int d_C\lambda\,
 e^{-\lambda^TC D_W(m)\lambda/2}
 \operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
 (W_l-U_l)\mathcal O W_l^{-1}
 +U_l\mathcal O(W_l^{-1}-V_l^{-1})
 \Bigr\}\Bigr]\sum_y\chi(0,y)^T.
\end{aligned}
\tag{5}
\]

Each of the two equal-orbit terms on the left equals the right-side
term before the factor one half. Each cross-orbit term has a vanishing
first Haar moment in h or k. Thus the coefficient in (5) is exactly
one, with no dependence on beta, on the exterior, or on the fermion
source.

The matrices h and k in (5) express the covariance of the **full**
source factors just described; they do not prescribe rotating a bare
link while freezing its density. The complete Berezin change of
variables is what justifies this interpretation. The identity is
valid for arbitrary entries of the integrated source matrix, so no
finite occupation or spinor selection is involved.

Integrate (5) with the original conditional gauge weight and then
over the exterior. The equalities remain exact because every
integral is finite at fixed N. Apply the same rotations and exterior
to the backward transports and opposite source placement, and keep
their original signed sum. Equivalently, average jointly over all
marked vertex rotations; the vanishing open-path means in [1]
remove the cross terms in that joint average. In either calculation
both orientations, both arcs, both coherent orders, the transported
derivative and all magnetic face transports are assembled before any
absolute value. Formula (5) is a genuine integrated identity for
the surviving errors, not a test of a pointwise zero.

## 3. The angular derivative gives the same coefficient

The gauge derivative in the next calculation is the derivative of
the **whole interior star**, including the source's adjoint change
of variables. It is not the derivative of a single selected spatial
bond with the gluino held fixed. Write each derivative explicitly
through the original generators `T_k=-i sigma_k/2`.

For the first ordered contraction in (3), differentiating its left
and right open factors along the same endpoint rotation gives
`T_k(W_l-U_l)` and the negative of its complete right factor times
`T_k`. Their signed cross contraction is therefore

\[
\begin{aligned}
&-\sum_{j,k}\operatorname{tr}_{\mathbf2}
 \left[T_k(W_l-U_l)\mathcal O W_l^{-1}T_jT_k\right]\\
&\qquad=\frac34\sum_j\operatorname{tr}_{\mathbf2}
 \left[(W_l-U_l)\mathcal O W_l^{-1}T_j\right],
\qquad \sum_kT_k^2=-\frac34 I.
\end{aligned}
\tag{6}
\]

The complete Berezin weight and opposite current in (3) multiply
both sides of (6). The second ordered error gives the same factor,
with its own full left factor and right inverse-path difference.
Inverse orientation gives the same Casimir without changing its
inherited relative sign. Inverting this angular Casimir multiplies
by `4/3`; its composition with (6) is exactly one.

For the magnetic complement and the complete transported linked
coefficient, the relevant open factor is adjoint. A traceless
auxiliary matrix transforms by conjugation. The original generators
satisfy

\[
\sum_k[T_k,[T_k,F_{il}(x)]]=-2F_{il}(x),
\qquad \operatorname{tr}_{\mathbf2}F_{il}(x)=0.
\tag{7}
\]

The same identity applies to the traceless part of the whole linked
coefficient and to its complete adjoint source contraction. Cyclicity
of the auxiliary trace
gives a cross-Casimir factor 2. Its inverse contributes `1/2`.
The double-orbit connected formula consequently returns their
original contraction with coefficient one as well. This remains
true for their joint magnetic-plus-linked coefficient and for its
original Wilson stencil, divergence and curl.

Equations (5)–(7) explain why zero means of bare charged factors do
not make their complete signed covariance small. They establish no
inequality for a signed measure. They also do not exclude a small
answer after correlations among the original loop variables and the
complete source are integrated.

## 4. Separating orbit coordinates from the actual loop dependence

The separation can be made by an exact change of original Haar
variables, without inserting a restriction between charged factors.
For each vertex on either marked slice, use its outgoing temporal
link as the endpoint rotation variable, and apply the corresponding
gauge change so that this one link is the identity in the remaining
coordinates. Its target is on the following, unmarked slice. Since
`t>=12`, the chosen temporal links are distinct and form no loop.
Haar invariance on all other incident links gives a Jacobian exactly
one, vertex by vertex. There is one independent normalized Haar
orbit coordinate for each chosen link.

The full Wilson action is independent of these orbit coordinates.
After the complete adjoint change of Berezin variables, the density
and its ordered sources have precisely the covariance used in (5).
No plaquette variable, temporal holonomy or fermionic seam is set to
the identity. In particular the links carrying the rest of each
thermal arc remain in the integral. This is a reversible change of
integration variables in the original finite integral, not a new
model or a physical subspace restriction.

The actual non-orbit fluctuations in the two errors can be read
off without introducing a new source. The exact ordered identities
are

\[
\begin{aligned}
W_l-U_l&=(I-U_lW_l^{-1})W_l,\\
W_l^{-1}-V_l^{-1}&=W_l^{-1}(I-W_lV_l^{-1}),\\
(W_l-U_l)\mathcal O W_l^{-1}
 +U_l\mathcal O(W_l^{-1}-V_l^{-1})
&=W_l\mathcal O W_l^{-1}
 -(U_lW_l^{-1})(W_l\mathcal O W_l^{-1})(W_lV_l^{-1}).
\end{aligned}
\tag{8}
\]

The two closed products in the last line are the actual adjacent
temporal plaquette transports, in the common middle frame. They
remain on opposite sides of the whole source. Their inverse
orientations and the ordered four-edge magnetic transports remain
distinct. Thus orbit integration eliminates redundant frame
coordinates, while the signed loop/source correlation in (8)
survives. In the conditional two-copy identity [1, equation (11)],
the same full fermion polynomial must still be resampled with those
loop coordinates and with the common exterior.

There is no norm identification between that conditional source
and (2). The actual thermal histories are integrated before the
Hilbert–Schmidt square in (2). Squaring an unsewn conditional
amplitude and averaging its square would introduce an additional
nonnegative conditional variance and would change the signal.
The inherited complete-current gauge moments [4] apply to the
already formed complete column in (2). Equation (8) has not
converted the source on its right into a multiplier on that column.

## 5. An exact residual with the same complete current

The source-specific full Haar calculation in [1, equations (23)–(26)]
removes the central-slice zero-mode ambiguity. Each actual long
rectangle contains six distinct original links, so its fundamental
Casimir is `-9/2`; each adjacent or magnetic clover leaf has four,
giving `-3`. The disjoint complete opposite current contributes
another `-3`. Consequently the full source product has the exact
two-eigenvalue identity

\[
\begin{aligned}
&\sum_{e\text{ all original links},k}(L_e^k)^2
 \left\{[\text{the entire source in (1)}]
                       \sum_y\chi(0,y)^T\right\}\\
&=-\frac{15}{2}[\text{the entire source in (1)}]
                       \sum_y\chi(0,y)^T\\
&\quad+\frac32\left[\sum_x\chi^E(x)
 +\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
                   \sum_x\chi^B(x)\right]
                       \sum_y\chi(0,y)^T.
\end{aligned}
\tag{9}
\]

The timeslice of x is t. Every spinor output of (9) is retained.
The derivative is over all original links, including the long-path
spatial links on neighboring slices outside the conditional block.
The exterior response in [1, equation (16)] is therefore necessary
if the conditional integral is performed first. The central-slice
Laplacian alone cannot give (9), since the long rectangle is constant
under its central spatial derivatives.

Use the inherited original action and readout,

\[
S_{\mathrm{total}}=\beta\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 +\frac12\lambda^TC D_W(m)\lambda,
\qquad \ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G).
\]

One integration by parts in (9), followed by the original complete
spatial sums, both placements and readout, gives the exact equality

\[
\begin{aligned}
&\frac{\left|\operatorname{Re}\ell_2\!\left(
 \int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
 [\text{the entire source in (1)}]
                       \sum_y\chi(0,y)^T\right)\right|}
 {N^3Z_Nc_2(t)}\\
&=\frac{2}{15N^3Z_Nc_2(t)}\Biggl|
 \operatorname{Re}\ell_2\!\left(
 \int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
 \sum_{e\text{ all original links},k}
 L_e^k\!\left\{[\text{the entire source in (1)}]
                         \sum_y\chi(0,y)^T\right\}\right.\\
&\hspace{29mm}\left.\times
 \left\{\beta L_e^k\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 +\frac12\lambda^TC(L_e^kD_W(m))\lambda\right\}\right)\\
&\hspace{6mm}+\frac32\frac{I_2(\beta)}{I_1(\beta)}
 \operatorname{Re}\ell_2\!\left(
 \int dU\int d_C\lambda\,e^{-S_{\mathrm{total}}}
       \sum_x\chi^B(x)\sum_y\chi(0,y)^T\right)
 -\frac32N^3Z_Nc_2(t)\Biggr|.
\end{aligned}
\tag{10}
\]

There is only **one** absolute value on the entire residual on the
right. Before that last absolute value the signed equality has
coefficient `-2/15`, exactly as in [1, equation (25)]. The force
derivative obeys the full product rule and differentiates whichever
of the two separated sources contains the original link e. Its
fermionic part adds the full four-gluino source. Both Wilson hopping
orientations occur in `L_e^kD_W(m)`. No force square or second
density derivative has been introduced.

Equation (10) is a precise alternative comparison target at
`beta_N=4 log N`. It uses the same complete electric-plus-magnetic
signal on both sides and keeps the magnetic mixed term inside the
force/current cancellation. It neither divides by a signed
conditional mean nor uses an independently normalized electric,
magnetic, source-free or unmarked column. Its algebraic coefficients
are fixed: solving (9) gives `1/5` times the adjacent-plus-magnetic
pairing minus `2/15` times the force pairing; completing that first
pairing by the full current gives exactly (10).

What remains open is smallness of the **whole** residual on the
right of (10), relative to (2), after every original gauge and
Berezin integration. The orbit identity (5) supplies no such
smallness. The previously controlled scalar subtraction
`0 < 1-I_2(beta_N)/I_1(beta_N) < 3/(8 log N)` also supplies no bound
for this residual. Neither the magnetic mixed term nor the signed
four-gluino force may be removed from it. No pointwise comparison of
the coefficient in (8), and no coupling-window average, has been
substituted for the requested estimate.

## 6. Exact audit and outcome

The companion checker has two exact finite algebra groups. It audits
the common-frame endpoint covariance of the actual forward and inverse
transport errors, and the fundamental/adjoint orbit and cross-Casimir
identities. Arbitrary symbolic entries represent the already completed
Berezin payload; the checker does not replace that payload by a
selected fermion occupation or a selected spinor row. Its finite
SU(2) average is used only to verify Haar moments that are exactly
matched on the displayed polynomial space, as explained in the
checker. It is not a quadrature of the original gauge measure.

The force/current identity (9)–(10) is proved in the companion
conditional calculation and checked there on its actual original
path supports. The checks in this note do not count that same
Casimir calculation again as an additional group.

No small signed physical estimate, controlled-residual limit,
numerator sign, admissible tuned mass or additional original scored
leaf is proved. The reviewed score remains `1011/25=40.44`; the
ledger and original acceptance criteria are unchanged. The full
interacting `N=36` integral was not executed.

## Sources

1. This packet, `conditional/joint_conditional_haar_identity.md`,
   equations (6)–(18), (21)–(26): exact interior-star centering,
   complete connected payload, exterior response and native force
   residual.
2. PR 220 input,
   `b08_joint_density_20261129/comparison/transported_linked_coefficient.md`,
   equations (3)–(5), (9)–(10), and
   `ward/joint_density_contact_ward.md`: complete source and cut.
3. PR 220 input,
   `b08_multibond_linked_20261129/transfer/whole_linked_two_step_transfer.md`,
   equations (7a)–(7e), and
   `b08_combined_current_20261129/transfer/combined_source_contacts.md`,
   equations (1), (6)–(9): whole linked source and its original
   density orders.
4. PR 220 input,
   `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (16), (20), (23): actual complete-current normalization
   and the locations of its inherited moments.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/connected_current_estimate`.
