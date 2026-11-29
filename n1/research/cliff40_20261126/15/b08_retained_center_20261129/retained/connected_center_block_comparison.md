# A current-relative center-connection estimate for the complete force insertion

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/center_retained_estimate`. Direct Ward lane, Issue 149, B08.3.
Input PR 224, `222f2573eea286cfd93775789f1a290222240bed`.
The insertion is equation (10) of PR 221,
`673c63e3422c158c5b1def06541a77e08d8e5579`; its equality to the
complete insertion used by sibling PR 223,
`c9db87beb60f435f279905616445aeb4fd897132`, is checked separately
in this packet. The forest source below is pinned to PR 207,
`9b2b66c2bf155a6590552a8bd86e509806048b42`.

## Statement and scope

For the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad\beta_N=4\log N,
\quad\max\!\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592},
\tag{1}
\]

the complete signed force/current bracket admits the following
replacement. At each fixed adjoint field, expand only its finitely
many fundamental path factors into their center characters. Average
the entire local factor at time `t` and the entire local factor at
time zero separately under the **same original conditional center
law**. Keep the full complementary Pfaffian, all adjoint link
dependence, and all spinor/source orders outside these scalar center
averages. In particular the gauge force is averaged jointly with
the source which its differentiated link meets.

The difference between the original signed bracket and this
replacement, divided by its actual original denominator, has uniform
logarithmic upper rate

\[
\boxed{-\frac43}
\qquad\text{at speed }N\log N.
\tag{2}
\]

The denominator is exactly

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{3}
\]

The same rate compares the original bracket restricted to at most
`2N` center-disagreement faces with the replacement just described.
It also holds with `3N` in place of `2N`. The replacement uses the
full conditional center law, not a conditional law restricted by
the area cutoff.

This is a bound on an explicitly identified **difference of signed
integrated insertions**. It does not bound the remaining signed
adjoint integral by a small multiple of (3). It does not prove an
endpoint sign, determinant margin, admissible mass, or a scored leaf.

## 1. The complete polynomial to which the comparison applies

Retain the original linked source literally:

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
\tag{4}
\]

The outgoing bond is `e=(x,i)` and the incoming bond is
`b=(x-e_i,i)`, in their original middle frame. The spinor index `b`
has its original separate meaning. Every temporal transporter is
retained. The polynomial in the signed bracket is

\[
\begin{aligned}
&\sum_{e\ {\rm all\ original\ links},k}
 L_e^k\!\left\{[\text{the entire source in (4)}]
                    \sum_y\chi(0,y)^T\right\}\\
&\quad\times\left\{
 \beta L_e^k\sum_p
       \left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
 +\tfrac12\lambda^TC(L_e^kD_W(m))\lambda\right\}\\
&+\frac32\frac{I_2(\beta)}{I_1(\beta)}
       \sum_x\chi^B(x)\sum_y\chi(0,y)^T
 -\frac32\sum_x\chi(x)\sum_y\chi(0,y)^T.
\end{aligned}
\tag{5}
\]

Apply the original `Re tr(C gamma_0 [integrated matrix])` readout
and the original half-average of the two conjugate placements.
No summand is assigned a physical sign. The second line contains
the full forward and backward Wilson bilinear and therefore the
complete four-gluino insertion after multiplication by the two
sources. Its coefficient is center-invariant because the full
adjoint Wilson operator, and its derivative with respect to an
original link, are center-invariant.

The final current-subtraction term is kept as the original current
product **before** center averaging. Its integral is the known
`-3/2` multiple of (3). The preceding magnetic complement remains
separate in the same signed bracket. In the replacement this current
product is treated along with the rest of (5); its center-connection
error is included in (2). The comparison denominator itself remains
(3).

## 2. Which center characters occur

Choose a fundamental representative over a fixed adjoint field,
and use the inherited `xi_f` for the relative sign of elementary
face `f`. Its exact conditional law sums all periodic fundamental
lifts with their original Wilson weights, including every flat
lift. The Majorana density and all its complementary Pfaffians are
constant on this fiber. Positivity is used only for this finite
conditional Wilson law and for the absolute cofactor measure in
the comparison estimate.

Each adjacent electric or magnetic leaf in (4) carries one face
sign. Each native six-link rectangle carries the product of its
two adjacent temporal face signs. The scalar identity terms in
the expansion of (4) vanish under `tr(T_j)` as in the matched
inventory. Differentiating a path at an original link does not
change its center character, since the center commutes with each
generator insertion. Each plaquette of the gauge force contributes
one further face sign.

For an individual path term after differentiating the full product
in (5), group that gauge-force plaquette with the source whose
path contains the differentiated link. The two supports are
disjoint at the original cut; hence each differentiated path term
has an unambiguous such assignment. The center degrees are:

| Summand of the complete polynomial | Face-sign factors near `t` | Face-sign factors near zero |
|---|---:|---:|
| Gauge force, derivative on linked source | at most 3 | 1 |
| Gauge force, derivative on opposite full probe | at most 2 | at most 2 |
| Complete fermion force, either derivative placement | at most 2 | 1 |
| Magnetic and complete-current subtraction | 1 | 1 |

Repeated faces cancel modulo two; this only decreases the counts.
If either character becomes constant, its connected center term
is zero. The smaller nonempty face set thus has at most two faces.
All Grassmann variables and their original order remain in the
coefficient. No gluino factor is moved through another source.

The native rectangle lies between times `t-1` and `t+1`; the probe
clover lies between `-1` and `1`. A gauge-force plaquette meets a
link of the source which is differentiated. Spatial force faces
can therefore lie at most one layer from that source time, and
temporal force faces have centers at most `3/2` layers from it.
Dual spatial faces keep those half-integer times; dual temporal
faces extend half a layer from the corresponding integer time.
Consequently every dual face of either block lies within time
radius two of its source, even when that block carries the gauge
force. This conservative support statement includes both bond
orientations and both conjugate source placements.

## 3. Replica exchange for the entire local characters

Here `A` and `B` denote only the two finite face sets of one term
in the preceding table; they are not new physical sources. Write
`xi_A=product_{f in A} xi_f` and likewise for `xi_B`. The two
conditional replicas are denoted by superscripts one and two.
They are auxiliary center lifts of the **same** adjoint field,
not the two independent physical histories used in `P` and
`hat delta`.

The exact finite conditional identity is

\[
\begin{aligned}
&\mathbb E(\xi_A\xi_B\mid\operatorname{Ad}U)
 -\mathbb E(\xi_A\mid\operatorname{Ad}U)
  \mathbb E(\xi_B\mid\operatorname{Ad}U)\\
&=\frac12\mathbb E\!\left[
 (\xi_A^{(1)}-\xi_A^{(2)})
 (\xi_B^{(1)}-\xi_B^{(2)})
 \mid\operatorname{Ad}U\right].
\end{aligned}
\tag{6}
\]

The disagreement between two lifts is an exact mod-two
plaquette cochain. Its dual connected components are separately
closed; a component need not be exact. Every nonexact component
has at least `N^2` faces, by its nonzero coordinate period, exactly
as in the pinned separated-center proof.
An exact closed tube may wrap around a torus direction; such a
tube can still be exchanged when it misses the other block. Only
nonzero two-dimensional cohomology invokes the `N^2` exception.

Suppose that every component meeting `A` is exact and misses `B`.
Simultaneously interchange the two replicas on all components
meeting `A`, using a fixed primitive for each such component.
The disagreement set is unchanged, so this is an involution.
The product of the two Wilson weights is unchanged face by face.
Every sign in `A` is either exchanged or was equal already;
therefore the first difference in (6) changes sign. No sign in
`B` changes, so its difference is unchanged. Those configurations
cancel exactly, including their original oriented cofactor.

Thus (6) is supported only on a component connecting the two
blocks or a nonexact component meeting the selected block.
One can select the smaller of `A,B`. Since each difference in
(6) has modulus at most two, its absolute value is at most twice
the conditional probability of this exceptional event. This is
a finite conditional Wilson probability; the signed physical
functional is never treated as a probability.

Set

\[
k=4(t-6)=\frac{4N}{3}-24.
\tag{7}
\]

This is a conservative integer threshold, not a claimed optimal
face count. A closed dual component joining the two time-radius-two
blocks has a connected projection onto the time circle. Along the
short arc it crosses at least `t-6` integer time planes strictly
between the two blocks. Along the other arc it crosses at least
`N-t-6=2t-6` such planes, which is no smaller. If the projection
covers the entire circle the same conclusion holds. At each of
these planes its intersection is a nonempty spatial mod-two
one-cycle. Every vertex has even incidence, and the periodic
cubic graph at `N>=36` has no cycle of fewer than four edges.
Each edge comes from a distinct dual temporal face, and a dual
temporal face meets exactly one integer plane. Hence the component
has at least `k` faces. Nonexact components satisfy

\[
N^2\ge k\quad(N\ge36),
\tag{8}
\]

and are covered by the same exceptional estimate. No thermal arc
is discarded or replaced by an exterior operator norm.

## 4. Integrated cofactor estimate

Use `P_{m,I}` for the original oriented complementary Pfaffian,
with `|I|=2l`. The pinned forest theorem states that for each fixed
`0<gamma<1` its partially tilted absolute integral is bounded by
`C_{gamma,l}(1+beta)^l` times a per-face factor
`C_gamma(1+log N)^6`. These constants are independent of `N,m,I`
on (1); no explicit numerical onset is supplied by that theorem.
Accordingly (9), (10), and (12) hold for all sufficiently large
admitted periods on (1), with the onset inherited from that
theorem. Their constants are displayed symbolically; they are
not numerical certificates at period 36.

For a prescribed set of `k` replica-disagreement faces, the two
original Wilson energies sum exactly to `2k`. Multiply their
average energy by `gamma beta`. The exceptional indicator is at
most its exponential times `exp(-gamma beta k)`.
Cauchy--Schwarz applies to the positive joint measure obtained by
the two conditional Wilson replicas and the absolute cofactor;
its two marginals are the same original one-history absolute
cofactor measure. The pinned partial-tilt theorem therefore
bounds this prescribed-set contribution by

\[
C_{\gamma,l}(1+\beta)^l
 \left[C_\gamma(1+\log N)^6e^{-\gamma\beta}\right]^k.
\tag{9}
\]

There are at most `80^(k-1)` connected `k`-face subsets through
each fixed root face in the inherited count. Each exceptional
component contains such a connected subset. Rooting at a face
in the smaller block costs at most two choices. Combining this
with the factor two from (6) proves

\[
\begin{aligned}
&\frac1{Z_m}\int W|P_{m,I}|
 \left|\mathbb E(\xi_A\xi_B\mid\operatorname{Ad}U)
 -\mathbb E(\xi_A\mid\operatorname{Ad}U)
  \mathbb E(\xi_B\mid\operatorname{Ad}U)\right|dH\\
&\le4\,80^{k-1}C_{\gamma,l}(1+\beta)^l
 \left[C_\gamma(1+\log N)^6e^{-\gamma\beta}\right]^k.
\end{aligned}
\tag{10}
\]

The original fundamental representative changes the signs of the
coefficient and of the character together. Both terms on the
left therefore give representative-independent integrated
insertions. All flat lifts remain counted. The argument uses
raw cofactors and does not divide by a fixed-field Pfaffian.

## 5. The whole signed force bracket and its original current scale

The matched PR 223 coefficient inventory for (5), after the full
spinor readout and original half-average, is

\[
\begin{aligned}
\text{degree two}:&\quad
  (18662400\beta+746496)N^6,\\
\text{degree four}:&\quad895795200N^6.
\end{aligned}
\tag{11}
\]

It counts path words before equal Grassmann monomials are combined,
so assigning their center characters does not increase it.
Multiplying (10) by these bounds gives the following explicit
upper bound for the **absolute difference of the two complete
signed brackets**, divided by (3):

\[
\begin{aligned}
\frac{4\,80^{k-1}N^3}{c_2(t)}
\Big[&(18662400\beta+746496)
            C_{\gamma,1}(1+\beta)\\
 &+895795200 C_{\gamma,2}(1+\beta)^2\Big]
 \left[C_\gamma(1+\log N)^6e^{-\gamma\beta}\right]^k.
\end{aligned}
\tag{12}
\]

Each numerical coefficient in (12) belongs to the full signed
polynomial; the estimate does not separately assign a positive
measure to its electric, magnetic, or four-gluino summands.

The sibling full-current estimate, on exactly (1), is

\[
\limsup_{N\to\infty}\sup_m
 \frac{-\log c_2(N/3)}{N\log N}\le4.
\tag{13}
\]

For each fixed `gamma<1`, the logarithmic upper rate of (12) is
therefore at most

\[
4-\frac{16\gamma}{3}.
\tag{14}
\]

The factors `80^k`, powers of `1+log N`, and the fixed offset in
(7) have zero rate at speed `N log N`. Taking the cutoff upper
limit first, and then the infimum over fixed `gamma<1`, proves

\[
\inf_{0<\gamma<1}\left(4-\frac{16\gamma}{3}\right)
=-\frac43.
\tag{15}
\]

There is no assertion of constants uniform as `gamma` tends to
one. Multiplication by the exact `-2/15` in the original signed
Haar identity preserves this rate. More precisely, the original
whole linked Ward pairing differs from `-2/15` times the completed
replacement bracket by this controlled error, with the original
sign convention and denominator. No new identity for a restricted
Haar integral is asserted.

## 6. Returning to the retained signed center

The matched sibling theorem bounds the difference between the
full bracket and its restriction to `|D|<=2N`, relative to (3),
at rate `-3`. Here `D` is the original disagreement from a
Wilson-maximizing periodic signature. Apply the triangle
inequality **after** establishing (10) with the full center law.
The difference between the retained bracket and the separately
averaged local-center expression is bounded by the sum of the
omitted-area error and (12). Its rate is

\[
\max\!\left(-3,-\frac43\right)=-\frac43.
\tag{16}
\]

For the common `3N` cutoff in the two-history comparison the
one-history omitted-area rate is

\[
4-\frac72\cdot3=-\frac{13}{2},
\qquad
\max\!\left(-\frac{13}{2},-\frac43\right)=-\frac43.
\tag{17}
\]

No restricted-domain integration by parts or replica swap is
used. In particular no derivative of the area indicator is
discarded, and the full center replicas are never claimed to
preserve the restricted area event.

## 7. What the remaining integral still contains

The replacement retains the product of the **two exact local
conditional center means at a shared adjoint field**. Here
"local" describes the face characters being averaged. Each mean
may depend on the entire adjoint configuration through the original
conditional center partition; no adjoint locality or independence
has been proved. Its
remaining adjoint integral contains the full ordered two- or
four-gluino cofactor and all local gauge-force/source correlations
inside each block. It is not a product of physical expectations,
nor a replacement by the maximizing lift or by flat gauge fields.
The two original independent physical histories remain independent
when the original numerator `P` and determinant `hat delta` are
formed.

### Complete-current corollary

Apply the same replacement to the original full
`(chi^E+chi^B)` selfcorrelation alone, retaining the original
`1/(N^3 Z_N)` normalization, readout, and half-average. In the
following display `c_2^sharp(t)` denotes only that replaced
scalar. The degree-two coefficient sum before normalization is
`331776 N^6`, from the same matched complete-current inventory.
Equation (10) gives, for all sufficiently large admitted periods,

\[
\frac{|c_2^\sharp(t)-c_2(t)|}{c_2(t)}
\le
\frac{1327104\,80^{k-1}N^3 C_{\gamma,1}(1+\beta)}{c_2(t)}
\left[C_\gamma(1+\log N)^6e^{-\gamma\beta}\right]^k,
\tag{18}
\]

where `1327104=4*331776`. The cofactor retains the original
Majorana density and both electric--magnetic cross terms.
The same order of limits as in (14)--(15) yields

\[
\limsup_{N\to\infty}\frac1{N\log N}\log\sup_m
\frac{|c_2^\sharp(N/3)-c_2(N/3)|}{c_2(N/3)}
\le-\frac43.
\tag{19}
\]

Since the original `c_2(t)` is strictly positive, (19) implies
`c_2^sharp(t)/c_2(t) -> 1` uniformly on (1), and in particular

\[
\frac12c_2(t)<c_2^\sharp(t)<\frac32c_2(t)
\tag{20}
\]

eventually. This is positivity of the integrated full-current
scalar by a relative comparison. It does not make the remaining
signed adjoint functional positive, and supplies no lower bound
for the physical tuning determinant. Every force estimate above
continues to use the actual denominator (3).

### Two independent physical histories

The rate (15) is normalized by one full current. Applying only
the inherited absolute connected-center estimate to both
independent Ward histories and dividing by `c_2(t)^2` would give

\[
2\cdot4-\frac{16}{3}=\frac83,
\tag{21}
\]

which supplies no vanishing two-history relative error. Hence
this calculation must not be substituted for the distinct
two-history `-5/2` sparse-area theorem, and it does not establish
the physical numerator sign or tuning determinant.

Consequently, on the forest family (1), vanishing of the original
signed force bracket divided by (3) is equivalent to vanishing of
the exact remaining adjoint expression divided by (3), since their
difference has the strictly negative rate (15). This equivalence
does not prove either vanishing statement.

The zero-disagreement sector still integrates every continuous
adjoint field. The remaining signed adjoint block integral has
not been estimated by a quantity tending to zero in units of
(3). Consequently the target

\[
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0
\]

remains open. The reviewed score stays `1011/25=40.44`.

## 8. Exact finite checks

`verify_connected_center_blocks.py` and its saved
`connected_center_block_checks.json` perform four finite check
groups, separately from the analytic estimate above:

1. Four multicharacter covariance identities of degrees `(3,1)`,
   `(2,2)`, `(2,1)`, `(1,1)` on an exact 16-state center surface
   fiber, with 256 ordered replica pairs for each character pair.
   All four covariances are nonzero and satisfy (6) exactly over
   rational numbers.
2. Weight preservation, involution, and sign reversal on 880
   good replica pairs, with 144 bad pairs retained. All good-pair
   sums vanish exactly. Separate component boundaries are checked
   over the field of two elements.
3. A signed outer-cofactor calculation keeps a shared local
   source/force character together. Its exact readout is `-2/3`;
   averaging the two local factors separately gives `-7/27`, an
   error `-11/27`. In a separate check, two independent histories
   give `-1/9`, whereas the unauthorized one-history substitution
   gives `-1/36`. These checks select the joint local-block and
   independent-history operations used in the proof.
4. Closed dual prisms along both arcs at periods 36 and 39,
   exact wrapping tubes of area `4N`, and nonzero-period
   coordinate sheets of area `N^2`. All mod-two boundaries are
   checked exactly. These finite examples check the topology and
   offset bookkeeping; they are not an asymptotic argument.

The runner accepts `--output <receipt>` or the read-only
`--check <receipt>`. It evaluates no original interacting Wilson
integral. The rate in (15) follows from the analytic proof and
the pinned input theorems, not from these fixtures.

## Pinned sources

1. PR 221 at `673c63e3422c158c5b1def06541a77e08d8e5579`,
   `b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md`,
   equations (1), (2), and (10): complete insertion and original cut.
2. PR 223 at `c9db87beb60f435f279905616445aeb4fd897132`,
   `b08_canonical_current_20261130/full_force_current_inventory.md`,
   equations (2), (3), and (10): literal insertion and full coefficient
   inventory; `complete_electric_column_and_cut_rate.md`, equations
   (18), (23), (24): complete-current floor and distinct omitted-area
   rates.
3. PR 207 at `9b2b66c2bf155a6590552a8bd86e509806048b42`,
   `b08_center_ward_20261128/separated_center_sources.md`, section
   "Two conditional center replicas": exact center exchange,
   prescribed disagreement energy, and rooted count. Immutable
   local copy: `inputs/pr207/separated_center_sources.md`.
4. Same PR 207 input, `reviews/canonical_adjoint_lift.md`, section
   "Contour geometry for the four-leaf source": closed dual
   surface slicing, both circle arcs, and nonexact component area.
   Immutable local copy: `inputs/pr207/reviews/canonical_adjoint_lift.md`.
5. PR 223's immutable copy of the same PR 207
   `forest_center_window.md`: partial tilts on the forest interval
   and the fixed-gamma-before-cutoff order of limits.
