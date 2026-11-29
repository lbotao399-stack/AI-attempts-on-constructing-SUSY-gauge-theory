# Complete force/current coefficients for the sparse center estimate

30 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/force_current_estimate`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Scientific input: PR 221, commit
`673c63e3422c158c5b1def06541a77e08d8e5579`.
The center-area estimate is a separate imported result of PR 207,
commit `9b2b66c2bf155a6590552a8bd86e509806048b42`.

## 1. The exact insertion to which the estimate applies

Use the original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta_N=4\log N,\qquad
\max\left(-\frac1{2592},-\frac{3}{25\log N}\right)
\le m\le\frac1{2592}.
\]

All gauge links, the original oriented Majorana integral, the
antiperiodic time seam, both source placements and both thermal arcs
remain. In particular the mass in this display is the original bare
mass. The norm against which the result is compared is exactly

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2.
\tag{1}
\]

The complete linked odd source is literally the one in PR 221,
`comparison/physical_orbit_covariance_and_residual.md`, equation (1):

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
\tag{2}
\]

The bond subscripts are the inherited outgoing `e=(x,i)` and incoming
`b=(x-e_i,i)`. The spinor index `b` has its original separate meaning.
All paths are the original gauge-covariant paths based at the middle
slice, including every temporal link. Expanding only the two ordered
products inside the auxiliary trace in (2) gives the adjacent electric
source, the magnetic complement and two six-link long paths. The scalar
identity terms vanish because `tr(T_j)=0`.

Before taking its one real absolute value, the force/current bracket in
PR 221, comparison equation (10), is the integral of

\[
\begin{aligned}
&\sum_{e\ {\rm all\ original\ links},k}
L_e^k\!\left\{[\text{the entire source in (2)}]
                   \sum_y\chi(0,y)^T\right\}\\
&\quad\times\left\{
\beta L_e^k\sum_p\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
+\tfrac12\lambda^TC(L_e^kD_W(m))\lambda\right\}\\
&+\frac32\frac{I_2(\beta)}{I_1(\beta)}
 \sum_x\chi^B(x)\sum_y\chi(0,y)^T
-\frac32\sum_x\chi(x)\sum_y\chi(0,y)^T.
\end{aligned}
\tag{3}
\]

Its spinor readout is the original
`Re tr(C gamma_0 [integrated matrix])`, with the original half-average
of conjugate source placements. The last line is the exact original
current product before integration. Thus its full integral is exactly
`-3 N^3 Z_N c_2(t)/2`. When restricting an integral, this product is
restricted along with every other term; it is not silently replaced by
a differently normalized current. The first line differentiates both
source coefficients wherever they depend on the selected link. The
second line retains the complete four-gluino source.

## 2. An explicit polynomial coefficient bound

The coefficient sum used below is the sum of absolute values of all
Grassmann coefficients, before equal ordered monomials are combined.
Combining equal terms, antisymmetrizing or discarding a repeated
Grassmann coordinate can only reduce this upper bound. The coefficients
are functions of the original compact links; take their supremum over
all such links. This is a bound on the existing source polynomial,
not a change of its spinor or color components.

The original generators satisfy `||T_j||=1/2`; hence a fundamental
unitary path has

\[
\left|\operatorname{tr}_{\mathbf2}(T_jU_{p})\right|\le1,
\qquad
\left|\operatorname{tr}_{\mathbf2}
 (T_jU_{p,1}T_kU_{p,2})\right|\le\frac12.
\tag{4}
\]

The second inequality also covers the minus sign and order from an
inverse-link derivative. Each Clifford matrix in the original electric
and magnetic coefficients has operator norm one; every matrix entry
therefore has absolute value at most one. The full current has three
electric and three magnetic planes. In either part, each plane has
four leaves with coefficient `-1/2` after
`tr(T_j U_p^{-1})=-tr(T_j U_p)` is used. For each fixed output spinor,
the coefficient sums are consequently bounded by

\[
\begin{aligned}
\sum_x\chi_a^E(x):&\quad
 3\cdot3\cdot4\cdot4\cdot\tfrac12\,N^3=72N^3,\\
\sum_x\chi_a^B(x):&\quad72N^3,\\
\sum_x\chi_a(x):&\quad144N^3.
\end{aligned}
\tag{5}
\]

These factors count the original planes, colors, input spinors and
clover leaves. They do not assume that the Clifford matrices are sparse.
The two long paths in (2) add
`3*3*4*2/2=36` per spatial site. Since `0<I_2/I_1<1`, the coefficient
sum of (2) is at most `180 N^3` for each output.

The readout matrix `C gamma_0` is unitary in the original frame, so a
bound of sixteen for its entrywise absolute sum is sufficient. Applying
this bound to the full two-source matrix gives

| Original two-source polynomial | Coefficient sum after the full readout |
|---|---:|
| Entire source (2) times the complete opposite current | `414720 N^6` |
| Entire magnetic current times the complete opposite current | `165888 N^6` |
| Entire current times the complete opposite current | `331776 N^6` |

Indeed these three constants are respectively
`16*180*144`, `16*72*144` and `16*144*144`.
The other conjugate placement has the same bounds; its original
one-half average does not enlarge them.

Every individual path in (2) has at most six distinct links; each
opposite current leaf has four. Their supports are disjoint at the
original cut. Differentiating the entire two-source coefficient and
summing over all original links and all three color derivatives costs
at most

\[
3\cdot\frac{6+4}{2}=15.
\tag{6}
\]

This is an incidence count applied to each original path product.
It does not insert a factor equal to the total number of lattice links.
Thus the coefficient sum of the differentiated first line of (3),
summed over its actual derivative indices, is at most

\[
15\cdot414720N^6=6220800N^6.
\tag{7}
\]

An original four-dimensional link belongs to six Wilson plaquettes.
Equation (4), including the action's factor one half, gives the complete
gauge-force bound

\[
\left|L_e^k\sum_p
\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)\right|
\le6\cdot\frac12=3.
\tag{8}
\]

For the Majorana force, the derivative of the original Wilson operator
has precisely two nonzero twelve-by-twelve site blocks: its forward and
backward hopping orientations. The spin factor `(1 +/- gamma_mu)/2`
has norm one. The adjoint derivative is `ad(T_k) Ad(U_e)` or
`-Ad(U_e)^{-1} ad(T_k)`, also of norm at most one. Multiplication by
the original unitary charge-conjugation matrix preserves this bound.
Each entry of either site block is therefore bounded by one. Keeping
both original orientations, the factor one half in the action gives
the coefficient sum

\[
\tfrac12\cdot2\cdot12^2=144
\tag{9}
\]

for `lambda^T C(L_e^k D_W(m))lambda/2`. The original temporal seam
changes only a sign. This argument holds for every original mass and
at fermionic kernel strata; it divides by no physical fermion matrix.

Combining (5)–(9) proves the following explicit bounds for (3):

\[
\begin{aligned}
\text{degree-two coefficient sum}
&\le
\bigl(18662400\,\beta+746496\bigr)N^6,\\
\text{degree-four coefficient sum}
&\le895795200N^6.
\end{aligned}
\tag{10}
\]

Here

\[
\begin{aligned}
3\cdot6220800&=18662400,\\
\tfrac32(165888+331776)&=746496,\\
144\cdot6220800&=895795200.
\end{aligned}
\]

The full derivative of both currents, every incident plaquette, every
spinor output, both hopping orientations and the entire four-gluino
term are included. The result controls the full signed bracket with
one common estimate. It does not assign independent signs to its
summands.

## 3. Application to the original sparse center-area error

The following use of the PR 207 theorem is explicit. Its `D` is the
plaquette-sign disagreement between an actual fundamental lift and a
Wilson-maximizing periodic signature of the same adjoint field.
All flat center signs and all adjoint links remain integrated. Its
`P_{m,I}` is the original oriented complementary Pfaffian for the
inserted coordinate set `I`, and `W` is the full original Wilson weight.
The center-area indicator is applied only after the full polynomial
(3) is formed.

For any fixed `L>0`, the omitted original-normalized integral of (3),
divided further by the actual full-current denominator (1), has the
explicit upper bound

\[
\begin{aligned}
\frac{N^3}{c_2(t)}\Bigg[&
\bigl(18662400\beta+746496\bigr)
\sup_{|I|=2}\frac1{Z_m}
 \int_{|D|>LN} W\,|P_{m,I}|\,dH\\
&+895795200
\sup_{|I|=4}\frac1{Z_m}
 \int_{|D|>LN} W\,|P_{m,I}|\,dH\Bigg].
\end{aligned}
\tag{11}
\]

The absolute value of the entire omitted signed readout is bounded
by (11). The original `Z_m` and `Z_N` denote the same physical
vacuum in the two imported notations. The estimate sums the full
Grassmann polynomial before bounding its omitted integral. Fixed
coordinate counts and the explicit powers `N^6` and `beta` have zero
logarithmic cost at speed `N log N`.

PR 207's `sparse_center_current.md`, equation (3), gives the upper
rate `-7L/2` for each cofactor term in (11). Its
`reviews/forest_current_columns.md`, equation (1), gives upper rate
six for `1/c_2(t)` on the same forest mass interval. These two precise
inputs imply upper rate

\[
6-\frac{7L}{2}
\tag{12}
\]

for the entire force/current omission relative to (1). In particular,
retaining the original signatures with at most `2N` disagreeing faces
gives rate at most `-1`. The same conclusion for the linked-current
pairing itself follows from its `414720 N^6` coefficient bound and
the degree-two cofactor theorem. These are errors relative to the
actual fully integrated current, not an average of squared conditional
amplitudes.

## 4. The restricted Haar identity has a controlled mismatch

The full untruncated source-specific Haar identity in PR 221 is

\[
[\text{integral of (3)}]
+\frac{15}{2}
[\text{linked source (2) paired with the complete opposite current}]
=0.
\tag{13}
\]

Every bracket includes the original readout and both source placements.
Split each original integral in (13) into `|D|<=LN` and `|D|>LN`.
The sum on the retained region equals minus the sum on its complement.
Its degree-two and degree-four coefficient bounds are consequently

\[
\bigl(18662400\beta+3856896\bigr)N^6,
\qquad895795200N^6,
\tag{14}
\]

because `746496+(15/2)*414720=3856896`.
It has the same relative upper rate (12), hence at most `-1` for
`L=2`.

No Haar integration by parts is performed on the restricted domain.
In particular no derivative of its discontinuous indicator is set to
zero. Equation (14) bounds the full resulting mismatch by the original
integrated complement. It retains the complete source contacts and
four-gluino term and is valid whether or not the retained region has
a convenient smooth boundary.

## 5. Mathematical scope

This computation proves that the entire matched force/current bracket
and the linked source admit the PR 207 sparse-area reduction with a
vanishing error at the original complete-current scale. It supplies an
explicit finite coefficient bound that certifies applicability of the
fixed-degree cofactor theorem.

The retained signed force/current integral has not been bounded by a
small multiple of the current. Neither a tuned bare mass nor the
original `N mathfrak m_N -> 0` condition follows from (12). The result
uses the forest interval displayed above; it does not assert the same
tail theorem on the rest of the original negative-mass cap. The input
score remains `1011/25=40.44`; no completed scoring leaf is claimed.

The source-count arithmetic in (5)–(10) and (14) was evaluated with
Python's exact rational integers. That arithmetic is not a new physical
integral evaluation or an independent verification of the imported
analytic forest and current-floor theorems.

## Sources

1. PR 221 at the input commit,
   `n1/research/cliff40_20261126/15/b08_joint_haar_block_20261129/conditional/joint_conditional_haar_identity.md`,
   equations (19)–(26): original native polynomial and full source-specific
   Haar response.
2. Same input,
   `b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md`,
   equations (1), (2), (9), (10): original linked source, current norm and
   full signed force/current bracket.
3. Same input,
   `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (2), (4)–(6), (15)–(22): full Wilson matrix, original clovers,
   Majorana normalization, hopping derivatives and source contacts.
4. PR 207 at `9b2b66c2bf155a6590552a8bd86e509806048b42`, under
   `n1/research/cliff40_20261126/15/b08_center_ward_20261128/`,
   `sparse_center_current.md`, equation (3), and
   `reviews/forest_current_columns.md`, equation (1): the precise
   cofactor-tail and complete-current lower-rate inputs, respectively.

Signed: `/root/force_current_estimate`, ChatGPT, GPT-6 Astra Pro.
