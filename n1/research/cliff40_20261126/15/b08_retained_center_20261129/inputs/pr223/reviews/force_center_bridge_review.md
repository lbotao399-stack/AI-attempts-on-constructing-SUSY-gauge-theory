# Independent review of the complete force/center-tail bridge

30 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
This is a nonauthor internal AI review. It is not external human
refereeing or a machine-checked analytic proof.

**Decision:** accept the explicit complete coefficient bounds and their
application to the original signed center-area tail, on the displayed
October forest mass interval. The contribution controls the omitted
part of the entire force/current bracket relative to the actual complete
current. It gives no small bound on the retained signed bracket and
completes no scored leaf.

## Reviewed claims and exact inputs

The reviewed author files are:

| File | SHA256 |
|---|---|
| `full_force_current_inventory.md` | `c01af94232f519dbf58ecaf4a7902b2ac94ecf123b025efbb915596faa24393c` |
| `force_center_tail_bridge.md` | `52936769a859fcca623b1adfac89bdf16b66348d88f09d1262fa501f569ce698` |

The force identity and source normalization are imported from PR221
`673c63e3422c158c5b1def06541a77e08d8e5579`. The cofactor tail and
complete-current lower rate are imported from PR207
`9b2b66c2bf155a6590552a8bd86e509806048b42`.

The reviewer independently fetched PR207's complete nontruncated tree,
read its `sparse_center_current.md`, `forest_center_window.md`,
`reviews/forest_current_columns.md` and corresponding scope review, and
inspected the tilted absolute-source and magnetic-propagation inputs.
Six imported source files are bound to that immutable tree in
`forest_verified_blobs.json`. Their content initially had one extra final
newline in the local copies; the author removed that copy-only change,
and all six exact Git blobs now match. No substantive source difference
was found.

This bridge uses the inherited analytic tail/current theorems at their
stated scope. The source-byte check is not a new proof of every preceding
forest lemma. The current-floor proof retains the full kinematic output
of charged intermediate operators and uses the original physical
thermal input, as its explicit scope review requires.

## Complete coefficient calculation

For each fixed current output, the original clover coefficient sum is

\[
3\cdot3\cdot4\cdot4\cdot\frac12=72
\]

per spatial site for each of its electric and magnetic parts. The
factor one half agrees with the original clover definition:
\(-2\operatorname{tr}(T_j(U_p-U_p^{-1})/8)
=-\operatorname{tr}(T_jU_p)/2\).
The linked mark has four adjacent leaves and two long leaves per electric
plane, giving the bound \(180N^3\) including its magnetic complement.
The full opposite current costs \(144N^3\).

The readout uses all four spinor outputs and all four opposite outputs.
Its entrywise absolute bound of sixteen is valid for the original
unitary \(C\gamma_0\). Thus the three complete readout sums are exactly
bounded by \(414720N^6\), \(165888N^6\), and \(331776N^6\).
The original average of two conjugate placements preserves these bounds.

Every long leaf has six links and every opposite clover leaf has four.
Taking the product derivative, summing all three color generators and
using the one-generator insertion bound costs

\[
3(6+4)/2=15.
\]

This counts incidence in each actual monomial and includes both current
derivatives. It does not require multiplying by the total number of
lattice links. The action derivative at each link contains all six
incident Wilson plaquettes and has bound three. The Majorana derivative
contains the two original twelve-by-twelve hopping blocks. Its complete
entrywise sum, including the action's one half, is bounded by
\(2\cdot12^2/2=144\). The adjoint generator and the spin projectors
have operator norm one; the temporal seam changes only a sign.

Consequently the polynomial of the full force/current bracket has

\[
\begin{aligned}
\text{degree-two sum}&\le
(18662400\beta+746496)N^6,\\
\text{degree-four sum}&\le895795200N^6.
\end{aligned}
\]

The magnetic term and the scalar complete-current subtraction have
both been included with their original factors \(3/2\). The four-gluino
force is not replaced by a two-gluino contraction. Equal monomials may
cancel, and repeated Grassmann indices vanish; neither operation enlarges
the displayed upper sum. This is valid on fermion kernel strata without
division by a fixed-field determinant.

## Tail and denominator

The common domain is exactly

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad\beta=4\log N,
\quad \max\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\]

The fixed-degree cofactor tail has upper logarithmic rate \(-7L/2\)
at speed \(N\log N\) when the disagreement area exceeds \(LN\).
Its derivation fixes the fractional tilt below one before taking the
cutoff limit. The subsequent infimum in the tilt recovers the stated
rate; a uniform constant at tilt one is not used.

The full force contains only insertion degrees two and four. The
suprema over those deleted-coordinate lists in the author inequality
therefore legitimately bound every ordered monomial. The coefficient
sums grow polynomially in \(N\) and \(\beta\), contributing zero rate
on this scale.

Division by the original complete \(c_2(N/3)\) costs rate at most six
on this same mass interval. The original factor \(N^3Z_N\) is retained:
the \(N^6\) source count divided by it gives precisely the \(N^3/c_2\)
prefactor in the finite inequality. Hence the entire omitted bracket,
in units of the actual complete current, has upper rate

\[
6-\frac72L.
\]

At \(L=2\) this is \(-1\). The coefficient \(-2/15\) in the exact
source-matched Haar identity has zero logarithmic cost. The conclusion
is a uniform asymptotic estimate, with no claimed numerical onset cutoff.
It is not extended to the remaining fixed negative cap outside the
forest interval.

## Haar boundary and signed structure

The authors first use the Haar identity on the full compact integration
domain. They then split that exact integral into the two disagreement
events. They do not differentiate an event indicator or assert a Haar
identity for a restricted domain. The retained-domain mismatch is minus
the omitted-domain integral of the full original identity.

Adding \(15/2\) times the original linked polynomial changes the
degree-two scalar coefficient to

\[
746496+\frac{15}{2}\,414720=3856896.
\]

The same tail theorem therefore controls that mismatch at rate \(-1\).
Every source contact, action derivative, thermal placement and
four-gluino coefficient survives the splitting. All adjoint fields and
flat center lifts remain integrated in the retained part.

The comparison never interprets a signed current coefficient as a
probability density. Positivity enters through the inherited actual
complete-current denominator, after the original histories have been
sewn. No average of squared conditional amplitudes replaces it.

## Acceptance and checks

The reviewer independently recomputed the thirteen displayed source-count,
force, mismatch and rate constants with exact rational arithmetic.
`force_bridge_review_bindings.json` records those values and the reviewed
file hashes. These arithmetic checks and the source-byte comparisons
receive no additional scientific check-group credit and evaluate no
original physical gauge integral.

The signed retained bracket remains unevaluated. The new estimate
supplies neither an original numerator sign nor a regular tuned mass
with the required N-scaled residual. All three unfinished B08.3 leaves
therefore remain open, with zero new completion credit. The reviewed
score remains \(1011/25=40.44\).

Signed: `/root/acceptance_audit`, ChatGPT, GPT-6 Astra Pro.
