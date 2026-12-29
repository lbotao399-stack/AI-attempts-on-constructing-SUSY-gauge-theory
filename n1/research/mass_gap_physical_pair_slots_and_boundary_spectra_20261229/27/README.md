# U14 · measured tags through an auxiliary occupied history

Import `XuGap.Sprint27SmoothColumns`. All new declarations are in
`XuGap.Sprint27`. The entry module imports the other ten modules. The
upstream baseline is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`.

**Result.** Form ordinary measured tags on the original links. Remove the
contact on the remaining microscopic variables once, apply the four-box
columns, and read the empty auxiliary word. The resulting scalar at held
links is the original measured scalar pushed through the specified gauge
chain. Integration over the terminal links returns the original integral.
The theorem allows different measured and auxiliary depths. It requires
neither an inverse for the column nor a nonzero vacuum coefficient.

| Entry | Scope |
|---|---|
| [`tree_then_four`](../XuGap/Sprint27SmoothColumns.lean#L145) | U01 with two ordinary tags, arbitrary ternary birth levels, the tree on the original links, common noise and four-box auxiliary steps. Assumes measurability and integrability of the explicit fine density. |
| [`integrate_numerator`](../XuGap/Sprint27TwoTimes.lean#L104) | Any number of selected fine rows with the original field-order phase and literal U01 numerator. Same analytic hypotheses for that numerator's integrand. |
| [`magnetic_four`](../XuGap/Sprint27SmoothColumns.lean#L153) and [`common_return`](../XuGap/Sprint27MagneticSource.lean#L111) | At every terminal configuration the two P occupation readings equal the existing `atTerminal` functions. Their integrability and compensated integrals follow for the same auxiliary data. Instantiate `common_return (H.aux .magneticP) K`. |
| [`occupied_readings`](../XuGap/Sprint27Readings.lean#L109) | The finite conjugated coefficient pairing of Readings (2) for any actual terminal `State`. Requires local integrability of the labels and the nested bond integrals at the specified held point. |

## Proof

**1. Moving an already selected word.** Let $E(V)=\bigwedge_{\mathbb C} V$
and let $T$ be the space of measured labels. Write $D_J$ for the
successive left contractions in the displayed order, followed by setting
all unused labels to zero. The contraction rule is
$$
 \partial_d(vp)=d(v)p-v\partial_d p.
$$
In particular it carries the sign of every crossing. The proof of
[`coeff_word`](../XuGap/Sprint27OrderedSource.lean) compares the two least
indices. A missing index gives zero, an unselected smaller letter survives
to the augmentation and gives zero, and equal heads reduce to the tails.
Thus `assemble` recovers each increasing coefficient exactly. The same
argument with a polynomial in the remaining slots as coefficient gives
[`extract_table`](../XuGap/Sprint27JointTable.lean#L65).

Write $C_L=\prod_b(1+c_b u_b v_b)$. The inverse is the reverse product
with every $c_b$ negated since $(u_bv_b)^2=0$. For the microscopic
contact, `microContact` uses every ordered pair of actual slots with
$c_{ij}=(C^{-1})_{ij}/2$ in `slotOrder`. This is the finite product
form of the Grassmann exponential. Any two quadratic monomials commute by
four odd exchanges, including the zero products with repeated slots.
The Lean cancellation proof also works without reordering those factors.

For arbitrary $p\in E(T\oplus V)$, let
$R_B p=\Lambda(1_T\oplus B)(C_L^{-1}p)$, with the inverse supported
only in $V$. Each tag derivative crosses a residual pair with two
minus signs. Naturality of contraction under a linear map then gives
$$
 D_J R_B p=\Lambda B(C_L^{-1}D_Jp),\qquad
 [1]D_J R_Bp=[J]\,p(\text{tags},0).
$$
These are [`move_tags` and `empty_return`](../XuGap/Sprint27TagTransport.lean#L155).
The second follows because the augmentation of the inverse is one and a
linear substitution preserves augmentation. [`mixed_survives`](../XuGap/Sprint27Birth.lean#L77)
also reads one old tag and one terminal letter. For measured map $A$
the result is the fine two-letter coefficient on $(tA,dB)$, even with
pure tag noise and residual contact present.

**2. Physical A source.** In [`actual_mixed`](../XuGap/Sprint27ActualSource.lean#L57)
the coefficient at a measured word and residual word is the pinned
`leftSourceCoefficient` on their concatenation, computed by the original
finite Berezin expansion. Its sign uses the total length. This construction
retains odd intermediate words and their mixed terms. Conversion to field
order multiplies once by $(-1)^{k(k-1)/2}$. The two-time formula below
uses left source order.

[`Boxes`](../XuGap/Sprint27MeasuredTree.lean) retains every factor of three in
the side. Each pullback uses the actual triple gauge links for the next
coarser step, the increasing-coordinate root path, the real adjoint
matrix, unchanged spin and weight $1/9$. For levels $r,s$ the two
columns are $v_i=(a3^i)^2 Q_{3^i}^T f_i$. Measured ordinary rows are
$\sqrt a v_i$. The shared noise factors use the Joint Kernel birth law,
one pair for every $0\le b<\min(r,s)$ with coefficient
$a3^b v_r^T C^{-1}v_s$. [`shared_births`](../XuGap/Sprint27TwoTimes.lean#L27)
sums them, and `double_contact` gives the exact returned coefficient
$$
  Z^{\rm left}_2(\sqrt a v_r,\sqrt a v_s)
  + \frac{a(3^{\min(r,s)}-1)}2\,(v_r^T C^{-1}v_s)Z_0 .
$$
All summands are undivided. In particular the first term survives as a
possible contribution when $Z_0=0$. The construction implements the
published birth law at the already formed tag stage. Deriving that law
again from sequential normalized Gaussian integrals is outside this lemma.

**3. Auxiliary columns.** [`Block.entry`](../XuGap/Sprint27SmoothColumns.lean#L76)
sums over all $L^{16}$ draws of four independent four-dimensional
uniform centered boxes, retaining their multiplicities. Use the complete
signed `orderWord` for their summed displacement and the upstream
`avgOrders` over 24 coordinate orders, including lifts which share an
endpoint. The multiplier is $L^2/\sqrt L$. The A branch takes
`spinSeam` at each forward link or the underlying forward link of a
backward step. The P branch uses periodic spin and `seam`, with
`periodic_entry` proved against `BasedLoop.pathProduct`. The wave
multiplier on each column is $e^{z/2}$. Acting by $B$ on coefficient
columns means substituting $B^T\eta$ in the source. `composite_reset`
identifies the one-shot expression with sequential exterior maps on the
chain, after a single contact removal. No equality of the measured and
auxiliary maps or free symbols is needed.

**4. Conditional integration.** [`Path` and `pathOut`](../XuGap/Sprint27HeldChain.lean)
retain every intermediate gauge configuration of a `BareChain`.
The label law at the complete gauge path is a probability measure.
The evaluation uses the path's column before the label integral. At the
empty terminal word the integrand is constant in those labels. By
induction on the gauge chain the remaining nested integrals equal
`Chain.out` applied componentwise to the fine read. The original
`chain_integral` now applies to real and imaginary parts. For general
terminal words `held_move` gives the exact pullback expression under the
integrals. `Valid` in [Readings](../XuGap/Sprint27Readings.lean) records
sufficient integrability at each bond for moving the whole finite test
pairing inside. At a singular held point a bare nested Lean integral
expression alone does not imply analytic integrability.

**5. Magnetic P occupation source.** [`phi`](../XuGap/Sprint27MagneticSource.lean)
uses the original plus ket, `plusX` on the plus slots and `eraseField`
on the remaining slots. The four marked creator slots are inserted in
order at fixed roots and then summed with the original profiles and mass
squared. `marked_full` uses `double_mass` for both signs. The subwords
in `markedState` are creator coordinates. The identification with the
two complete mass insertions is for the full four-letter word. Restoring
the ordinary residual contact and resetting cancels it exactly. The
empty coefficient gives the actual `emptyRead` or `doubleRead`.
Both use `twistedGauge`, the same chain and exactly one factor
$e^{-u}$. These equalities concern the two occupation columns at their
specified probe frequency. The probe exponent in `3^p.j` is independent
of the convolution count.

## Boundary

The auxiliary data include the supplied normalized gauge bonds, the
conditional label law, compatible links, actual origins and wave fits at
each path. A physical application must register their joint law as the
same undivided history, including repairs and tags. Neither a stationary
fit nor that disintegration is constructed here. Different normalized
gauge chains can give different densities at held links.

The test pairing is the coefficient formula of Readings (2). Identifying
it with a separately constructed interacting terminal ket still requires
the physical source identity. The P occupation proof does not establish
the fine P sign gap or the P Berezin comparison. The actual stationary
`ConnectedRows`, the ordered `Marked.original` and `Unmarked.original`
expansions, uniform costs, patch hypotheses and continuum identification
remain separate. No logarithm, vacuum division or scoring inference is
used.


See the [source table](SOURCES.tsv) and the [finite integral derivation](../History/README.md).
