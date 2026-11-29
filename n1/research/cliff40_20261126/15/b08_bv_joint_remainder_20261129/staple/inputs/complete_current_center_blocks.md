# Complete original current blocks and their matched Haar error

Author: ChatGPT, GPT-6 Astra Pro, internal agent `/root/source_norm_40`, for Li Botao.
Input: PR 229, `de25a119e610177b1b97456b57e6f7380c62cc61`, tree
`0b7e26b1116fe77b3e873a3eb6a04b51b18c46ef`.

The calculations below use the actual four-leaf Wilson clover and the
complete original Berezin polynomial. They give an exact source-specific
decomposition of its Haar second moment and a smaller, source-matched
gauge error. They do not evaluate the interacting current center or prove
a same-mass determinant margin. The reviewed score remains 40.44.

## 1. Original source geometry, including coherent clover corners

Throughout, `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and
`beta_N=4 log N`. The source, spinor readouts and seam are exactly those
in the frozen [original condition](inputs/original_condition.md) and
[current identity](inputs/current_and_ward.md). A geometric plaquette
means its plane and its canonical periodic anchor, without choosing a
different gauge field. For a plane `mu<nu`, the four clover paths based at
`x` have the geometric anchors

\[
x,\qquad x-\mu,\qquad x-\mu-\nu,\qquad x-\nu.
\tag{1}
\]

Their ordered holonomies, curvature coefficients, transports to the
source site, spinor factors and fermion sites remain distinct until they
are added with their original signs. Formula (1) groups terms by a
geometric boundary; it does not identify the clover amplitudes at different
corners.

The probe `chi(0)` has **24 distinct** geometric plaquettes. For the
timeslice sink `chi_t`, the three spatial planes contribute `3N^3`
geometric plaquettes, each with four clover descriptions. The three
temporal planes contribute `6N^3` geometric plaquettes, each with two
descriptions. The two temporal slabs have anchors `t-1` and `t`.
Consequently,

\[
\begin{aligned}
\text{original sink leaf descriptions}&=3N^3\,4+6N^3\,2=24N^3,\\
\text{original probe--sink leaf terms}&=24\,24N^3=576N^3,\\
\text{geometric probe--sink pairs}&=24(3N^3+6N^3)=216N^3.
\end{aligned}
\tag{2}
\]

For a probe plaquette `p` and a sink plaquette `r`, the superscript
`p,r` on an original source polynomial below means the sum of **every**
original term with those two geometric plaquettes. In particular,
`hat c_2^{p,r}` already includes all four or two coherent sink corner
amplitudes, the full spinor readout `tr(C gamma_0 ...)`, and the full
complementary Pfaffian. Before integration over the gauge field,

\[
\widehat c_2(U;m)=\sum_{p,r}\widehat c_2^{p,r}(U;m).
\tag{3}
\]

The retained Pfaffian is never divided out. Formula (3) is a polynomial
identity on singular retained charts as well as nonsingular ones. The
full four-spinor Berezin change in the frozen reality theorem applies
to each summand because it does not change a plaquette label. Thus every
`hat c_2^{p,r}` is real at real mass. None is asserted positive.

## 2. Exact cancellation of unmatched original Haar contractions

For each original link let `z_e` be independently either `+1` or `-1`,
and write `zU` for the links `z_e U_e`. The adjoint Wilson matrix, its
oriented Pfaffian and all adjoint transports are unchanged. The curvature
of a single geometric plaquette acquires the product of the four center
signs on its boundary. Therefore

\[
\widehat c_2^{p,r}(zU;m)
=\left(\prod_{e\in\partial p\,\triangle\,\partial r}z_e\right)
\widehat c_2^{p,r}(U;m).
\tag{4}
\]

Here `triangle` means edges present in exactly one of the two displayed
boundaries. Orientation is immaterial to this center sign, but remains
in the complete coefficient in (4).

The probe uses only edges incident to times `N-1,0,1`. Every current sink
in this packet uses only edges incident to times `t-2,...,t+2`. The two
sets of edges are disjoint. If two products in (4) agree for all center
signs, equality on the probe edges forces equality of the two probe
boundaries, and equality on the sink edges forces equality of the two
sink boundaries. An elementary plaquette at period at least three is
determined by its four-edge boundary. Thus different geometric pairs
`p,r` have different center characters. This argument does not require
an estimate on a four-plaquette surface.

Haar invariance under changing one link by its center sign now gives

\[
\boxed{
\left\langle\widehat c_2(U;m)^2\right\rangle_{\rm Haar}
=\sum_{p,r}
\left\langle\bigl(\widehat c_2^{p,r}(U;m)\bigr)^2\right\rangle_{\rm Haar}.}
\tag{5}
\]

This is the actual original unweighted second moment. Its summands are
complete polynomial squares. Expanding a coherent corner sum inside
one summand retains its signed off-diagonal corner terms. The number of
ordered original leaf-pair terms that survive before those corner sums
are formed is exactly

\[
24\bigl[3N^3\,4^2+6N^3\,2^2\bigr]=1728N^3.
\tag{6}
\]

The unreduced number is `(576N^3)^2`. These are counts of geometric leaf
terms, not counts of all Pfaffian monomials, arithmetic operations or
global tensor bond dimensions. Equation (5) does not give their
numerical integrals.

At the original period `N=36`, equations (2) and (6) give

\[
\begin{array}{c|r}
\text{original probe--sink leaf terms}&26\,873\,856\\
\text{complete geometric blocks}&10\,077\,696\\
\text{surviving ordered Haar leaf-pair terms}&80\,621\,568
\end{array}
\tag{7}
\]

The verifier enumerates the actual periodic clover anchors at `N=36`
and `N=39`; it does not assign independent auxiliary holonomies to the
clover leaves.

## 3. All six source readouts and all signed bilinears

The same argument retains both spinor readouts of each of `c`, `tau`
and `s`. In the following table a temporal slab is named by its anchor
time. Each multiplicity counts the number of original clover descriptions
inside a single geometric sink block, before its signed coherent sum.

| Complete family | Spatial sink plaquettes | Temporal sink plaquettes | Geometric sink blocks | Original sink descriptions |
|---|---:|---:|---:|---:|
| `c_1,c_2` | `3N^3`, time `t`, multiplicity 4 | `6N^3`, slabs `t-1,t`, multiplicity 2 | `9N^3` | `24N^3` |
| `tau_1,tau_2` | none | `12N^3`, slabs `t-2,t-1,t,t+1`, multiplicity 2 | `12N^3` | `24N^3` |
| `s_1,s_2` | `6N^3`, times `t-1,t+1`, multiplicity 4 | `12N^3`, slabs `t-2,t-1,t,t+1`, multiplicity 2 | `18N^3` | `48N^3` |

The factors `+1/2` and `-1/2` of the centered difference stay inside
each `s` and `tau` block. The negative electric part of `S_0` also stays
inside each `s` block. For any two original families in this table,

\[
\left\langle\widehat a\widehat b\right\rangle_{\rm Haar}
=\sum_{\substack{p,r\ \text{present in both}\text{ original families}}}
\left\langle\widehat a^{p,r}\widehat b^{p,r}\right\rangle_{\rm Haar}.
\tag{8}
\]

The letters `a,b` in (8) range over the six existing readouts only. The
right side remains signed when the two readouts differ. Counting
ordered original leaf-pair terms in these complete contractions gives

\[
\begin{array}{c|rrr}
&c&\tau&s\\\hline
c&1728N^3&576N^3&576N^3\\
\tau&576N^3&1152N^3&1152N^3\\
s&576N^3&1152N^3&3456N^3
\end{array}.
\tag{9}
\]

Equation (8) applies in particular to all thirteen complete Haar
bilinears of the pinned packet; no extra physical readout is substituted.
The only common `s`--`c` or `s`--`tau` sectors have electric sink
curvature. On these sectors `S_0=-T_0` before any contraction. Hence it
also reproduces the original exact Haar identities

\[
\left\langle\widehat s_i\widehat c_j\right\rangle_{\rm Haar}
=-\left\langle\widehat\tau_i\widehat c_j\right\rangle_{\rm Haar},
\qquad
\left\langle\widehat s_i\widehat\tau_j\right\rangle_{\rm Haar}
=-\left\langle\widehat\tau_i\widehat\tau_j\right\rangle_{\rm Haar},
\quad i,j\in\{1,2\}.
\tag{10}
\]

These are Haar error identities. The Wilson gauge weight can supply
other center boundaries, so (10) is not a physical mixed-center identity.

## 4. Match the actual character center to the same source blocks

The original one-history Wilson weight is

\[
w(U)=e^{-6\beta_NN^4+\beta_N\sum_p x_p(U)},
\qquad x_p(U)=\tfrac12\operatorname{tr}_{\mathbf2}U_p.
\tag{11}
\]

The finite weight `w^{char,J}` is exactly the product of the finite
character kernels in the frozen
[character theorem](inputs/structured_character_tail.md), not a
different source or measure. For either weight, append `p,r` to denote
the following finite average over **all** original link center signs:

\[
w^{p,r}(U)
=\frac1{2^{4N^4}}\sum_{z\in\{\pm1\}^{4N^4}}
\left(\prod_{e\in\partial p\triangle\partial r}z_e\right)w(zU).
\tag{12}
\]

This is exact integration bookkeeping. Every source block in (3) is
retained. A center change of variables in the full Haar integral gives

\[
\boxed{
\begin{aligned}
\widehat c_2(m)
&=\sum_{p,r}\int dU\,
\widehat c_2^{p,r}(U;m)w^{p,r}(U),\\
\widehat c_2^{\mathrm{char},J}(m)
&=\sum_{p,r}\int dU\,
\widehat c_2^{p,r}(U;m)w^{\mathrm{char},J;p,r}(U).
\end{aligned}}
\tag{13}
\]

All signs in each complete source block and in the center average are
combined before a bound. Finite-character coefficients have parity
`(-1)^n` under a plaquette center sign. Thus the second line of (13)
can equivalently be contracted by summing exactly those complete
plaquette representation assignments whose odd-representation
boundaries equal `partial p triangle partial r`. The coefficients and
link tensor contractions of **all** such assignments must be retained.
This is the exact source-specific condition on the original character
current center.

Cauchy--Schwarz on each complete source block, and then on the list of
blocks, yields

\[
\begin{aligned}
\left|\widehat c_2-\widehat c_2^{\mathrm{char},J}\right|
&\le\sum_{p,r}
\sqrt{\left\langle(\widehat c_2^{p,r})^2\right\rangle_{\rm Haar}}
\sqrt{\int dU\,
\left|(w-w^{\mathrm{char},J})^{p,r}(U)\right|^2}\\
&\le
\sqrt{\left\langle\widehat c_2^2\right\rangle_{\rm Haar}}
\sqrt{\sum_{p,r}\int dU\,
\left|(w-w^{\mathrm{char},J})^{p,r}(U)\right|^2}.
\end{aligned}
\tag{14}
\]

Orthogonality of the distinct center characters proves

\[
\sum_{p,r}\int dU\,
\left|(w-w^{\mathrm{char},J})^{p,r}(U)\right|^2
\le\int dU\,|w-w^{\mathrm{char},J}|^2.
\tag{15}
\]

Thus (14) is no larger than the global Haar `L^2` weight-error bound
using the same actual source norm. It is also no larger than using the
supremum weight error because normalized Haar measure has total mass
one. A strict improvement and a relative current margin still require
evaluation of the quantities in (13)--(14).

Equation (14) is not a certificate by itself. The required sufficient
test on the original mass window is the actual strict inequality

\[
\widehat c_2^{\mathrm{char},J}(m)
>
\sqrt{\left\langle\widehat c_2(U;m)^2\right\rangle_{\rm Haar}}
\sqrt{\sum_{p,r}\int dU\,
\left|(w-w^{\mathrm{char},J})^{p,r}(U)\right|^2},
\tag{16}
\]

with its signed left side evaluated, not replaced by a diagonal moment.
No such inequality is established here for an actual mass.

## 5. Exact signed gauge remainder and the original staple batch

Finite center-sign orthogonality gives an explicit exact formula for
each squared error appearing in (14):

\[
\begin{aligned}
&\int dU\,\left|(w-w^{\mathrm{char},J})^{p,r}(U)\right|^2\\
&=\frac1{2^{4N^4}}\sum_z
\left(\prod_{e\in\partial p\triangle\partial r}z_e\right)
\int dU\,
\bigl[w(U)-w^{\mathrm{char},J}(U)\bigr]
\bigl[w(zU)-w^{\mathrm{char},J}(zU)\bigr].
\end{aligned}
\tag{17}
\]

To prove (17), expand the square of (12), make the center change
`U -> zU` in one factor, and combine the two center assignments by their
linkwise product. There is exactly one free center assignment after
this change. All four signed terms in the product in (17) remain.

For the full--full term, write
`z_p=prod_{e in partial p} z_e`. Its exact integrand is

\[
w(U)w(zU)
=e^{-12\beta_NN^4+
\beta_N\sum_p(1+z_p)x_p(U)}.
\tag{18}
\]

Consequently every plaquette coupling in this auxiliary correlation is
either zero or `2 beta_N`. Apply the same disjoint temporal batch as in
the frozen [exact staple theorem](inputs/exact_independent_link_integration.md):
the selected temporal links start at spatial coordinates with
`x_1+x_2+x_3=0 mod 3`. There are exactly `N^4/3` of them and no original
plaquette contains two selected links. For each selected link, its
actual staple vector in (18) is the sum of its six oriented real
plaquette coefficient vectors, weighted individually by
`beta_N(1+z_p)`. Its length is at most `12 beta_N`.

The exact selected-link integral is therefore the same entire function

\[
\int dH(U_e)e^{v_e\cdot q_e}
=\sum_{k=0}^{\infty}\frac{|v_e|^{2k}}{4^k k!(k+1)!}
=\frac{2I_1(|v_e|)}{|v_e|},
\tag{19}
\]

including value one at a zero staple. For a full--finite term, retain
the signed finite character polynomial, replace its selected-link
coordinates by the corresponding derivatives of (19), and use the
single full weight's actual signed staple. For a finite--finite term,
apply the exact zero-staple Haar tensors to the complete product of
character polynomials. This is a direct exact contraction prescription
for every term of (17), with all center signs combined before an
absolute bound. Its finite character polynomial has the actual degree
induced by `J`; the degree-thirteen source bound does not apply to it.

For the actual source second moments in (5) and (8), the same operation
uses zero-staple Haar tensors on every edge and the full degree-twenty-six
source polynomial. All corner contributions within a geometric block
are summed first. The exact temporal batch can be used before any
remaining tensor-network contraction. Neither this order of integration
nor (17) supplies the missing numerical global contractions.

The one shared gauge field in (17) is an auxiliary error norm only.
The physical numerator and determinant still integrate two independent
original thermal histories. Each history has its own center-sign
average; no identification of those histories is made.

## 6. Mass contacts, force shifts and normalization contacts

The original mass insertion is
`Sigma=(1/2) sum_x lambda_x^T C lambda_x`. It has no gauge center charge.
The mass derivative of each complete current block therefore stays in
the same geometric center sector:

\[
\partial_m\widehat c_2^{p,r}(U;m)
=-\widehat{(c_2\Sigma)}^{p,r}(U;m).
\tag{20}
\]

Repeated derivatives insert the full even powers of `Sigma`, retaining
all original complementary Pfaffian minors. The finite character
coefficients and the weights in (12) have no mass dependence. For a
source with explicit mass dependence, its explicit derivative must be
added before taking its center average. No fine Pfaffian or retained
source row is held constant during differentiation of a factorized
expression.

The original left-invariant link derivative `X_{e,a}` commutes with
every center change, because `z_e` is central. Thus it preserves the
center character of a complete source block. A plaquette force term
has its own boundary character:

\[
(X_{e,a}x_q)(zU)
=\left(\prod_{f\in\partial q}z_f\right)
(X_{e,a}x_q)(U),\qquad e\in\partial q.
\tag{21}
\]

Here `q` labels an original incident plaquette, not a fermion mode or
a different probe. Multiplying a source block by this force changes
its boundary label from `partial p triangle partial r` to
`partial p triangle partial r triangle partial q`. For an arbitrary
edge boundary, define its weight average by the same formula (12),
with that boundary in the center-sign product. Then the exact derivative
of the full weight sector is

\[
X_{e,a}w^{p,r}
=\beta_N\sum_{q\ni e}(X_{e,a}x_q)
\frac1{2^{4N^4}}\sum_z
\left(\prod_{f\in\partial p\triangle\partial r\triangle\partial q}z_f\right)
w(zU).
\tag{22}
\]

Haar integration by parts retains both terms:

\[
0=\int dU\,(X_{e,a}\widehat c_2^{p,r})w^{p,r}
+\int dU\,\widehat c_2^{p,r}(X_{e,a}w^{p,r}).
\tag{23}
\]

The first term includes the source-row derivatives and full Pfaffian
derivatives. Equation (22) displays the additional force sectors
explicitly; they are not discarded for failing to be one of the
unvaried current sectors. Repeated ordered derivatives retain the
derivative of each plaquette force and every corresponding multiple
boundary change. No commutativity of the original gauge derivatives
is assumed.

For the finite character weight, the additional term is exactly the
center average of

\[
X_{e,a}w^{\mathrm{char},J}
-\beta_N\sum_{q\ni e}(X_{e,a}x_q)w^{\mathrm{char},J}.
\tag{24}
\]

The frozen character theorem evaluates its single-plaquette factor
as

\[
-e^{-\beta_N}\left[
I_{J+1}(\beta_N)\frac{d}{dx_q}\operatorname{tr}_{(J+1)/2}(U_q)
+I_{J+2}(\beta_N)\frac{d}{dx_q}\operatorname{tr}_{J/2}(U_q)
\right],
\tag{25}
\]

multiplied by `X_{e,a}x_q` and every other finite plaquette factor,
then summed over the six incident plaquettes. Taking (12) of that
complete expression retains its exact center sectors and all signs.
The original cubic breaking insertion and the source variation are
additional terms, not substitutes for (24).

In particular, the current decomposition does not assert that the
complete breaking source has only the `216N^3` current sectors. Its
force and cubic terms retain their own original polynomial and all
required center changes. Exact BV pushforward and Haar integration
commute coefficient by coefficient with these finite center sums.

Both physical readouts keep the original normalization
`hat c_2^2=(Z_N c_2)^2`. Their derivatives therefore retain

\[
\partial_m\frac{P}{\widehat c_2^2}
=\frac{\partial_mP}{\widehat c_2^2}
-\frac{2P\,\partial_m\widehat c_2}{\widehat c_2^3},
\qquad
\partial_m\frac{\widehat\delta}{\widehat c_2^2}
=\frac{\partial_m\widehat\delta}{\widehat c_2^2}
-\frac{2\widehat\delta\,\partial_m\widehat c_2}{\widehat c_2^3}.
\tag{26}
\]

## 7. Verification and exact remaining gap

`verify_complete_current_blocks.py` checks the frozen input blobs,
enumerates the actual four clover paths on periodic lattices, checks
their geometric anchors and center boundaries, enumerates all original
sink descriptions at periods 36 and 39, verifies the complete
intersection counts (9), and checks the finite center-sign convolution
behind (13)--(17) on genuine original plaquette boundaries. The last
check is an exact finite-group identity, not a physical Pfaffian or
gauge-center evaluation. It verifies signed coherent combinations and
the source-matched norm inequality without an auxiliary clover model.

Equations (3)--(26) hold along the actual prescribed trajectory and
through all retained-kernel charts. Nevertheless their uncomputed
quantities are substantial: the signed finite character contractions in
(13), the complete block second moments in (5), and the signed
correlations in (17). No lower relative current margin, same-mass
determinant exclusion or physical numerator sign follows from the
counts or from (10).

The acceptance requirement still needs an admissible sequence satisfying

\[
\beta_N=4\log N,\qquad |m_N|\le\frac1{2592},\qquad
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|\longrightarrow0.
\tag{27}
\]

No such sequence is supplied by this source packet. No completion
increment is claimed; direct Ward, the rubric and the scoring ledger
are unchanged.
