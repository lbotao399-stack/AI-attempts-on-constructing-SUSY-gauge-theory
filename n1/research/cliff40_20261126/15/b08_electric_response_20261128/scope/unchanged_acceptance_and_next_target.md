# Unchanged acceptance and the next actual physical calculation

Human operator: Li Botao. Audit: ChatGPT, GPT-6 Astra Pro,
`/root/acceptance_audit`. Existing Issue 149, task `cliff40-15`, original
Wilson–Majorana route. Input: `1720a3f3f4ee8fa7eec212b41b415f98b860664a`.
The live Issue and its latest comments were read; it remains open and
assigned to `lbotao399-stack`. No ownership, publication or canonical
metadata mutation was performed.

## 1. Exact score granularity

The live input ledger has Git blob
`4a0f975695c375749f5ec003b4810b16af37dee8`, equal to the inspected local
ledger. Map 1.3.0 has 75 milestones and 81 atomic gates. Wilson has 40
complete and 41 incomplete atomic gates. Recursive rational accounting gives

\[
\text{accepted}=\frac{202}{5},\qquad
\text{requested threshold}=\frac{809}{20},\qquad
\text{smallest available increment}=\frac15,
\]

\[
\boxed{\frac{202}{5}+\frac15=\frac{203}{5}=40.60>40.45.}
\]

The incomplete weights are exactly three fifths, seventeen one-point gates,
and twenty-one two-point gates. There is no incomplete 0.05 gate.
Partial results, new tests and new documentation earn zero points under
these unchanged criteria. Native route scores cannot be added to Wilson.

[The complete machine-readable audit](unchanged_gate_inventory.json) preserves
every one of the 41 acceptance statements, its dependencies and its exact
weight. The main alternatives were inspected beyond B08:

| Gates | Number | Current missing supplier |
|---|---:|---|
| B08.3–B08.5 | 3 | Actual tuning; compatible additive trajectory; critical source/locality identification. |
| B09 | 1 | The same physical trajectory satisfies chirality, positivity and source hypotheses together. |
| C14 | 1 | Physical-resolution source and composite normalization on a domain containing the interacting critical trajectory. The bounded-row result is expressly insufficient. |
| C15–C18 | 4 | Actual output-to-input closure, physical running recursion, uniform iteration and normalized source control. |
| D01–D12 | 12 | The actual continuum hierarchy, interaction, physical-volume limit and reconstruction. Fixed-spacing positivity alone cannot close D07. |
| E07–E16 | 10 | The complete physical defect limit and renormalized currents, contacts and quantum consistency. Formal local algebra cannot close E15. |
| F01–F10 | 10 | Actual continuum charge operators, domains, algebra and vacuum. |

All A gates, all B gates outside B08 and B09, C01–C13, and E01–E06
are already complete on this route. C14 is the closest alternative whose
prerequisites are available, but its missing critical normalization theorem
is broader than one endpoint calculation. No uncredited algebra-only gate
was found.

## 2. What completes the next fifth

B08.3 requires actual Wilson masses at the prescribed interacting coupling
data, at every cutoff required by the construction, with either an exact
original Ward zero or sufficient residuals satisfying the original
`N` times mass limit. It permits other complete existence proofs instead of
endpoint signs or uniqueness. A single successful finite-cutoff integral
does not meet its quantified acceptance.

The fixed-mass reference theorem, complete spatial-zero determinant floor
and conditional relative-shape certificate now in
`b08_massive_endpoints_20261128/` remain reference or conditional results.
They do not complete B08.3. B08.4 and B08.5 keep their distinct obligations;
no full C14/C15 theorem or physical spectral gap is added to B08.3.

## 3. Best concrete next estimate: connected beta marks of actual ratios

The new massive strategy permits a fixed numerical accuracy at the original
endpoints `m=+1/2592` and `m=-1/2592`. Its five actual ratios are

\[
\frac{c_1}{c_2},\qquad
\frac{\tau_1}{c_2\sinh|\log(1+m)|},\qquad
\frac{\tau_2}{c_2\sinh|\log(1+m)|},\qquad
\frac{s_1}{c_2\sinh|\log(1+m)|},\qquad
\frac{s_2}{c_2\sinh|\log(1+m)|}.
\]

The already proved `c2>0` makes these ratios well defined throughout the
original real coupling domain. Their beta derivatives use the existing
complete gauge-action-mark identities. The source-free normalization mark
cancels from each quotient, while the two marked current amplitudes and
their relative sign remain. This is a concrete connected-current estimate,
not a source-free partition estimate.

For each of these five ratios at both endpoints, the immediately useful
target is a bound of `1/64` on the integral of the absolute beta derivative
from `4 log N/K_0` to infinity, for all sufficiently large admitted periods.
The endpoint reference itself is eventually within `1/64` of the full
massive limit. The published relative certificate would then give the
actual `1/32` hypothesis and its explicit endpoint signs and determinant
positivity. The task is to estimate these actual marked source integrals;
restating this sufficient bound is not a new theorem.

This route permits the physical current's common decay rate to move under
interactions. A mass shift of order the coupling can change raw current
amplitudes exponentially at separation `N/3`; it need not change all five
ratios by a large amount. Raw absolute source bounds do not establish the
needed cancellation between the marked numerator and denominator.

The original condition permits a fixed positive `K_0`, not only `K_0=1`.
Thus an actual estimate consisting of a controlled coefficient times `K_0`
plus a remainder tending to zero would be useful, provided that coefficient
is independent of `N` and `K_0` on a stated positive interval. Choose `K_0`
small enough once, then retain it for the whole cutoff sequence. A separate
coupling chosen at each cutoff remains inadmissible. This freedom does not
complete C16's later matching to fixed physical coupling data.

The existing compact-reference proof obtains its limit through the central
logarithmic residue. It supplies no automatic uniform power-series rate in
inverse beta. A pure inverse-beta-squared derivative bound must therefore
be proved, including the compact flat-sector contribution, rather than
imported from formal weak-coupling counting.

## 4. A separate root-admissibility supplier is still required

The actual endpoint signs would force a zero of the continuous original
numerator `P`, but the original mass is undefined at a common zero of
`P` and `widehat delta`. The complete common-zero theorem gives

\[
P=\widehat\delta=0
\quad\Longleftrightarrow\quad
\tau_1=\tau_2=0.
\]

One must therefore establish a regular crossing, sufficient nearby residual
witnesses, or a suitable complete degree argument. Positivity and strictness
of the full current Gram matrix alone do not exclude both mixed electric
responses vanishing. The earlier actual electric/magnetic independence
result expressly retains this gap; its positive Gram matrix can have an
electric column orthogonal to the full probe. No missed positivity theorem
was found that already resolves it.

The first recommended mathematical deliverable is consequently an actual
endpoint connected-mark bound. A successful second deliverable must settle
admissibility of the induced crossing. Together, with the existing complete
conditioning, these can close B08.3 and earn its unchanged whole fifth.

This audit contributes no scientific completion credit and changes no
criterion, weight or accepted status.
