# Complete sibling insertion matching and one common retained center

29 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/center_source_match`. Task `cliff40-15`.
Primary input: PR 224, `222f2573eea286cfd93775789f1a290222240bed`.
Its force identity is inherited unchanged from PR 221,
`673c63e3422c158c5b1def06541a77e08d8e5579`.
The separately authorized sibling is PR 223,
`c9db87beb60f435f279905616445aeb4fd897132`.

The two siblings use the same complete insertion. The transfer of the
sibling tail estimates is therefore valid on its stated forest mass
interval. A common retained region of at most `3N` disagreement faces
in each original history gives force/current error rate `-13/2` and
original numerator/determinant error rate `-5/2`. These errors control
the omission, not the signed integral that remains.

## 1. Literal source, action and cut match

PR 221 comparison equation (1) and PR 223 inventory equation (2) have
identical mathematical tokens, apart from whitespace and TeX spacing:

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

Here `e=(x,i)` and the incoming bond `b=(x-e_i,i)` are the inherited
bond labels; the spinor index `b` retains its separate original meaning.
The paths have their original common middle frame at `x_0=t`, including
all temporal transport links. The two products retain their displayed
matrix order and relative minus sign. Both sources use the full magnetic
clover and the full opposite current.

The comparison equation (10) in PR 221 is the signed integral of the
following complete polynomial, multiplied by `-2/15`, before its final
absolute value:

\[
\begin{aligned}
&\sum_{e\ {\rm all\ original\ links},k}
 L_e^k\!\left\{
 \left[
 \left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)\sum_x\chi^B(x)
 -\frac12\sum_{x,i,j}\gamma_0\gamma_i
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]\lambda^j(x)
 \right]\sum_y\chi(0,y)^T\right\}\\
&\qquad\times\left\{
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 +\frac12\lambda^TC(L_e^kD_W(m))\lambda\right\}\\
&+\frac32\frac{I_2(\beta)}{I_1(\beta)}
             \sum_x\chi^B(x)\sum_y\chi(0,y)^T
 -\frac32\sum_x\chi(x)\sum_y\chi(0,y)^T.
\end{aligned}
\tag{2}
\]

The link sum outside the derivative and the link labels inside each
source have their literal original product-rule meaning: each original
link derivative acts on every occurrence of that link in either source.
Writing the spinor matrices acting on the original spinor in (2) leaves
all four output positions open. It does not select a spinor component.
Equation (2) is exactly PR 223 inventory equation (3), with its inherited
source (2) written out. In particular the last term is the current
product before integration; restricting (2) restricts that term also.

Both calculations integrate with

\[
S_{\mathrm{total}}=
\beta\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TCD_W(m)\lambda,
\qquad d_C\lambda=\frac{d\lambda}{\operatorname{Pf}(C)},
\qquad \ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G).
\tag{3}
\]

The full signed readout is `Re ell_2`, with the original one-half
average of conjugate source placements. There is no theta phase in
either original action. The links are periodic, the Majorana field is
spatially periodic and temporally antiperiodic, and all flat center lifts
are included. The force contains the same full Wilson matrix, both
hopping orientations, and the same seam signs. Its fermion bilinear
multiplies the differentiated two-source polynomial and remains a
four-gluino insertion. No fixed-field inverse is introduced.

The physical field in both packets is the original `lambda` of (3).
The inherited transfer normalization is

\[
\lambda=\sqrt{2\kappa}\,\chi,
\qquad\kappa=\frac1{2(m+4)},
\qquad M_\kappa=2\kappa D_W(m).
\tag{4}
\]

Only in (4), `chi` denotes the inherited hopping field, as it does in
the normalization source; elsewhere `chi` is the original curvature
current. No field rescaling is performed between the two siblings.
The common positive Jacobian remains in their common partition and
does not change the oriented Pfaffian. The sibling canonical-density
proof explicitly retains both coherent source orders, the linear and
cubic Gaussian contacts, and the scalar density connection. These are
not extra replacements for the linked source (1).

Finally, PR 221 comparison equation (2) and PR 223 inventory equation
(1) have the identical complete signal:

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{5}
\]

Both electric-magnetic cross terms, the four output spinors and the two
original thermal arcs are in (5). The improved sibling lower rate
applies to this fixed full-current combination. It is not a bound for
every complex electric-magnetic source direction.

## 2. The valid inherited rates and their common domain

Use exactly

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad\beta_N=4\log N,
\qquad
\max\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\tag{6}
\]

The sibling imports PR 207 at the fixed commit
`9b2b66c2bf155a6590552a8bd86e509806048b42`. Its inherited `D` is the
set of faces where the actual fundamental lift differs from a
Wilson-maximizing periodic plaquette signature of the same adjoint
field. The maximizing signature is chosen before the area split; ties
between distinct signatures form a Haar-null set. All adjoint fields
and all flat lifts are still integrated on each part. This event depends
only on the gauge field, not on the bare mass.

The inherited `P_{m,I}` denotes the oriented complementary Pfaffian
after deletion of the fixed original Majorana coordinate list `I`.
The inherited `W dH` is the full Wilson weight times normalized product
Haar. PR 207 sparse-area equation (3) states, for every fixed positive
`L` and fixed even number of deleted coordinates,

\[
\limsup_{\substack{N\to\infty\\3\mid N}}
\frac1{N\log N}\log\sup_{m,I}
\frac1{Z_N}\int W|P_{m,I}|\,
\mathbf1_{\{|D|>LN\}}\,dH
\le-\frac72L.
\tag{7}
\]

This is an absolute estimate on the omitted part of the already formed
original signed polynomial. It is not a probability inequality for a
signed source. The auxiliary fractional tilt is held below one before
taking the cutoff limit. No finite numerical onset follows.

The sibling's complete electric-column application, equation (18), gives

\[
\limsup_{\substack{N\to\infty\\3\mid N}}
\sup_m\frac{-\log c_2(N/3)}{N\log N}\le4.
\tag{8}
\]

The sibling's earlier inventory and bridge still display the older cost
six and resulting rate `-1` at `L=2`. The rates requested here use the
later proved cost four in (8), as its application equations (23)-(24)
state. They do not follow from the older displayed six alone.

After the complete spinor readout, the coefficient sums of (2) obey the
sibling's exact finite bounds

\[
\begin{aligned}
\text{degree two}&\le(18662400\beta+746496)N^6,\\
\text{degree four}&\le895795200N^6.
\end{aligned}
\tag{9}
\]

Consequently its omitted signed integral, divided by (5), is bounded by

\[
\begin{aligned}
\frac{N^3}{c_2(N/3)}\Bigg[&
(18662400\beta+746496)
\sup_{|I|=2}\frac1{Z_N}\int W|P_{m,I}|
             \mathbf1_{\{|D|>LN\}}\,dH\\
&+895795200
\sup_{|I|=4}\frac1{Z_N}\int W|P_{m,I}|
             \mathbf1_{\{|D|>LN\}}\,dH\Bigg].
\end{aligned}
\tag{10}
\]

Polynomial factors in (10) have zero logarithmic rate at speed
`N log N`. Equations (7)-(10) give exactly

\[
4-\frac72L;
\qquad L=2:\ -3;
\qquad L=3:\ -\frac{13}{2}.
\tag{11}
\]

The same rate applies to omission of the whole linked source paired
with the full opposite current: its coefficient sum is `414720 N^6`
and its Grassmann degree is two. The exact coefficient `-2/15` in the
full Haar identity changes neither rate.

Therefore one may use the same region `|D|<=3N` for the force/current
problem and for both original histories of the mass condition. In
particular replacing the force/current integral by its `3N` retained
part changes the full physical relative pairing by rate at most
`-13/2`; the denominator remains (5). The retained integral itself has
not been shown to be small.

## 3. Both original histories and the restricted Ward mismatch

Use the original unnormalized amplitudes from the original condition:
`hat s_i=Z_N s_i`, `hat tau_i=Z_N tau_i`, `hat c_i=Z_N c_i` and
`hat b_i=Z_N b_i`. Their sources are respectively
`partial_0^c S_0`, `partial_0^c T_0`, the full `chi`, and the full
`B_0`, each paired in its original order with the same full probe and
read out by `ell_i`. The centered differences retain both `t+1` and
`t-1`. The determinant and numerator are literally

\[
\widehat\delta=\widehat c_1\widehat\tau_2
              -\widehat c_2\widehat\tau_1,
\qquad
P=\widehat s_2\widehat\tau_1
              -\widehat s_1\widehat\tau_2.
\tag{12}
\]

Each product in (12) means the product of two independently integrated
complete gauge/Majorana histories, at the same `N,m,beta` and original
cut. It does not identify their gauge fields or replace either history
by a conditional expectation over the other.

Attach `ret` to these existing amplitudes when each history is restricted
to `|D|<=3N`; their vacuum is the signed restricted `Z_{N,ret}`. For
this restriction the sum over the opposite probe has exactly the same
volume factor as the unrestricted original definition. The maximizing
plaquette signature and the area event are translation covariant away
from their Haar-null ties. Spatial translation of the full original
measure therefore gives

\[
\ell_i\!\left(
 \int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
 \mathbf1_{\{|D|\le3N\}}
 \sum_x\chi(t,x)\sum_y\chi(0,y)^T\right)
 =N^3\widehat c_{i,\mathrm{ret}}.
\]

The same equality holds with the first source replaced by the original
centered `S_0`, centered `T_0` or full `B_0` source, yielding respectively
`N^3 hat s_{i,ret}`, `N^3 hat tau_{i,ret}` and `N^3 hat b_{i,ret}`.
Thus the inventory's full-probe sum and the original condition's probe
at the origin differ only by the displayed exact volume factor, also
on the retained center. There is no new probe or normalization.
This equality is at the original complex readout before taking a real
part. In particular (12) retains the original readouts; it does not
replace them by separate real parts inside the two products.

For example, the first difference in the numerator is exactly

\[
\begin{aligned}
\widehat s_2\widehat\tau_1
-\widehat s_{2,\mathrm{ret}}\widehat\tau_{1,\mathrm{ret}}
={}&(\widehat s_2-\widehat s_{2,\mathrm{ret}})
                                                    \widehat\tau_1\\
&+\widehat s_{2,\mathrm{ret}}
                   (\widehat\tau_1-\widehat\tau_{1,\mathrm{ret}}).
\end{aligned}
\tag{13}
\]

The original untilted fixed-degree cofactor bound bounds every normalized
row on either region by a polynomial. Equation (7) therefore gives
absolute rate `-21/2` for each ordered-product omission in (12).
The vacuum case of (7) gives the same rate for
`Z_{N,ret}/Z_N-1`; hence `Z_{N,ret}>0` eventually, and division by its
own signed vacuum preserves the rate. Dividing further by `c_2(t)^2`
costs at most eight by (8). This proves the sibling's literal transfer

\[
\limsup_{\substack{N\to\infty\\3\mid N}}
\frac1{N\log N}\log\sup_m
\frac{
 \left|\frac P{Z_N^2}-\frac{P_{\mathrm{ret}}}{Z_{N,\mathrm{ret}}^2}\right|
+\left|\frac{\widehat\delta}{Z_N^2}
     -\frac{\widehat\delta_{\mathrm{ret}}}{Z_{N,\mathrm{ret}}^2}\right|
}{c_2(N/3)^2}
\le 8-\frac{21}{2}=-\frac52.
\tag{14}
\]

The full-domain Ward equation is

\[
\widehat s_i+\widehat b_i+m\widehat c_i=0.
\tag{15}
\]

It is not an exact Ward equation on the retained domain. Instead,
without differentiating the discontinuous area indicator,

\[
\begin{aligned}
&\widehat s_{i,\mathrm{ret}}
 +\widehat b_{i,\mathrm{ret}}+m\widehat c_{i,\mathrm{ret}}\\
&=-\left[(\widehat s_i-\widehat s_{i,\mathrm{ret}})
 +(\widehat b_i-\widehat b_{i,\mathrm{ret}})
 +m(\widehat c_i-\widehat c_{i,\mathrm{ret}})\right].
\end{aligned}
\tag{16}
\]

All terms in the right side have only fixed Grassmann degree. In
particular `B_0` has its full cubic Wilson term and yields four-gluino
insertions against the probe. The inherited absolute cofactor theorem
therefore bounds (16), in vacuum units, at rate `-21/2`. It follows
algebraically that the possible two-history replacement has the exact
defect

\[
\begin{aligned}
&P_{\mathrm{ret}}
 -\left[\widehat b_{1,\mathrm{ret}}\widehat\tau_{2,\mathrm{ret}}
       -\widehat b_{2,\mathrm{ret}}\widehat\tau_{1,\mathrm{ret}}
       +m\widehat\delta_{\mathrm{ret}}\right]\\
&=\left(\widehat s_{2,\mathrm{ret}}
       +\widehat b_{2,\mathrm{ret}}+m\widehat c_{2,\mathrm{ret}}\right)
                                        \widehat\tau_{1,\mathrm{ret}}\\
&\quad-\left(\widehat s_{1,\mathrm{ret}}
       +\widehat b_{1,\mathrm{ret}}+m\widehat c_{1,\mathrm{ret}}\right)
                                        \widehat\tau_{2,\mathrm{ret}}.
\end{aligned}
\tag{17}
\]

In units of `Z_{N,ret}^2 c_2(N/3)^2`, the right side has upper rate
`-5/2`. Thus the original four-gluino Ward numerator can be used on the
common retained center only with this controlled mismatch retained.
Equation (17) does not identify the single-history force/current bracket
(2) with the two-history physical numerator (12).

The event defining the retained center is independent of `m`. Every
retained unnormalized row in (12) is consequently a polynomial in `m`,
obtained by integrating the finite Berezin polynomial over a fixed
compact gauge subset. The safe inherited degree bound `12N^4` for
`P_ret` and `hat delta_ret` still holds. Their continuity supplies the
continuity part of a proposed same-mass sign bracket. It does not supply
the signs or a determinant margin.

## 4. What has and has not transferred

| Matched object | Valid consequence | Remaining signed calculation |
|---|---|---|
| Entire force/current bracket (2), original signal (5) | Omitted rate `-3` at `2N`; `-13/2` at `3N` | Smallness of the complete retained bracket |
| Whole linked source (1), full opposite current | Same one-history relative rates | Signed linked/current cancellation |
| Original `P` and `hat delta`, two independent histories | Rate `-5/2` at `3N` per history in `c_2^2` units | Same-mass numerator signs and determinant margin |
| Original Ward rewrite of retained `P` | Exact defect (17), controlled at rate `-5/2` | Sign or residual control of the resulting retained expression |

No physical numerator sign, admissible tuned family or complete-current
relative bound for the retained bracket is proved here. The common-center
reduction is a consequence of the pinned estimates, not another completed
scoring leaf. The reviewed score remains `1011/25=40.44`; no ledger or
acceptance criterion is changed. No full interacting `N=36` integral is
evaluated.

## Source pins

All paths below are under `n1/research/cliff40_20261126/15/` unless stated
otherwise. The sibling's PR 207 copies are exact bytes of its own pinned
input, not later commits in that lane.

| Immutable source | Path and equations | Git blob |
|---|---|---|
| PR 221 `673c63e3422c158c5b1def06541a77e08d8e5579` | `b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md` (1),(2),(9),(10) | `f331e16320ec2ad11cfdeb0b0984b8ab3170aa95` |
| Same original source | `b08_ordered_current_20261129/physical/inputs/current_and_ward.md` (1)-(4),(19),(21) | `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` |
| Same original source | `b08_ordered_current_20261129/physical/inputs/original_condition.md` (2.1),(3.2) | `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba` |
| PR 223 `c9db87beb60f435f279905616445aeb4fd897132` | `b08_canonical_current_20261130/full_force_current_inventory.md` (1)-(3),(10),(11) | `b4db1d52df6e548323c297822e0da14dc61b6e75` |
| Same sibling | `b08_canonical_current_20261130/complete_electric_column_and_cut_rate.md` (18),(23),(24) | `74570bae2ad43c1da0534d66a37d6ba618213dcd` |
| Pinned PR 207 `9b2b66c2bf155a6590552a8bd86e509806048b42` | `b08_center_ward_20261128/sparse_center_current.md` (3) | `1910e533dd381b24580a6d67cfbd685221c88a4d` |
| Same pinned forest input | `b08_center_ward_20261128/sharper_current_window.md`, two-history product and normalization argument | `53e61f4dc758faab063f02ca8b7f572e62cad06a` |

The companion exact checker verifies the literal common source and
denominator, the finite coefficient and rate arithmetic, and identities
(13),(16),(17). These checks do not evaluate a signed retained gauge
integral or reprove the imported analytic forest/current-floor theorems.
