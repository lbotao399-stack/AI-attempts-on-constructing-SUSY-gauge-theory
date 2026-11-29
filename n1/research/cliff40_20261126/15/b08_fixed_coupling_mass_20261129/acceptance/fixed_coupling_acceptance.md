# Acceptance at the prescribed coupling

29 November 2026. Human operator: Li Botao.
Independent internal AI reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/fixed_acceptance_31`.
Input: PR 209, `aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.
Task: Issue 149, `cliff40-15`, original theta-zero Wilson–Majorana B08.3.

This is a read-only acceptance and prior-work audit. It neither proves a
new physical sign nor evaluates the original gauge integral. The ledger,
criterion, assessment and parallel PR 210 are unchanged.

## 1. Prescribed data and unchanged target

The current-input [original scalar certificate](inputs/original_scalar_residual_certificate.md),
equation (1), explicitly fixes the previously admitted constant to one:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad
g_N^2=1/\log N,\qquad \beta_N=4\log N.
\]

This current task therefore cannot replace the prescribed constant by a
generic permitted value. Nor can it replace an exact coupling value by a
window average. Rational enclosures of `4 log N`, followed by a rigorous
input-error bound, evaluate the same prescribed coupling and are allowed.

The current ledger is Git blob
`907edb7ca9bf348b5ca547bb87503470527a657d` and the assessment is
`378c320d152b09b8a3c6e5e20277fe6c76e2510b`. I independently fetched the
complete, untruncated current input tree and verified these identities.
I also retrieved the exact current [map 1.5](inputs/B08_refinement_1_5.md),
[map 1.4 adoption record](inputs/B08_refinement_1_4.md), and
[accepted-record excerpt](inputs/acceptance_input_excerpt.json).
That excerpt records a complete earlier audit of this same unchanged
ledger blob. I do not claim a fresh full download or replay of the
1,780,354-byte ledger here. File identities are in
[source_registry.json](source_registry.json).

The exact reviewed score is

\[
1011/25=40.44.
\]

| Existing leaf | Complete statement needed | Existing weight |
|---|---|---:|
| B08.3.3 | Actual strict negative original integrated numerator at every required lower search side on the common prescribed family, with usable strict margins | 0.04 |
| B08.3.4 | Actual strict positive original integrated numerator at the paired upper sides of exactly that family | 0.04 |
| B08.3.5 | Actual original admissible masses or permitted controlled residuals, with every remaining physical existence quantifier | 0.08 |

Thus completion of either actual sign leaf would give `40.48`. The
positive-side leaf needs the same declared paired search data but does
not depend on prior completion of the negative-side leaf; its stated
dependencies are B08.1 and B08.2. A complete
alternative original B08.3 residual construction discharges all remaining
leaves through their existing alternatives and would give `40.60`.
Neither weight is awarded to a partial proof or a new formulation.

## 2. Required cutoff set and finite prefixes

The negative-side leaf requires its strict sign for every regulator of
the declared construction family. Its exact text permits a separately
treated finite prefix only when the entire declared required set is
covered. If the declared family remains all `3|N`, `N>=36`, a theorem
giving only negative-side signs above a new threshold does not by itself
complete that leaf. Regular determinant masses on the omitted prefix do
not prove negative numerator signs there. Changing the declared set
merely to claim an otherwise incomplete sign leaf is not justified.

The complete residual alternative has a different finite-prefix logic.
Its physical limit only demands sufficiently small scaled residuals on
a tail. A proved actual tail family, together with actual regular cap
masses for the finitely many remaining required periods, can satisfy the
whole original acceptance. The inherited nonzero determinant polynomial
already supplies such finite-prefix regular masses. No extra exact-zero
or small-residual condition is imposed on that finite prefix.

Consequently, **a full physical endpoint integral at `N=36` is not a
mandatory additional gate** for a complete tail residual construction.
It also cannot be silently removed from an all-period endpoint claim.
The same distinction applies to any legitimately specified required
regulator family; the family must be stated and its actual full coverage
proved.

## 3. What the existing scalar certificate already supplies

At the original coupling, retain

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1.
\]

The hats are the original unnormalized complete signed amplitudes;
products retain independently integrated gauge histories. For each
positive rational physical precision `eta`, the already proved exact
equivalence is

\[
\boxed{
\widehat\delta\ne0\quad\text{and}\quad
N|P/\widehat\delta|<\eta
\quad\Longleftrightarrow\quad
P^2-(\eta/N)^2\widehat\delta^{\,2}<0.
}
\]

The existing theorem already encloses the full Pfaffian/Berezin source
polynomials, every original Haar integral and the exact logarithmic
coupling by rational arithmetic. Its dyadic search is sound and halts
if and only if an actual strict witness exists for the supplied period
and precision. Its post-success derivative estimate already provides a
positive-width interval of successful regular masses. This search is
not asserted total without the physical witness theorem.

The existing [constructive determinant calibration](inputs/constructive_original_mass_calibration.md)
also already supplies regular intervals at each fixed admitted coupling,
explicit determinant lower margins on a substantial portion of any cap
interval, and simultaneous absolute and relative conditioning. It does
not locate a small numerator value on that interval.

A new local slope and determinant-variation criterion can be a useful
implementation or sufficient lemma. To settle this task it must be
instantiated using actual integrated candidate values and bounds at the
prescribed coupling, with the required cutoff coverage. Merely replacing
the existing scalar search by another conditional search earns no credit.

## 4. Scope checks for proposed local certificates

The physical candidate, its certified interval and all derivative bounds
must concern the same complete original functions and coupling. A
strict determinant variation inequality about a candidate can exclude
zeros on a bracket; it supplies no numerator crossing by itself.
Conversely a numerator crossing needs original regularity or the
permitted nearby-residual analysis before it gives an admissible mass.

For a residual argument the original quantifier is: for every positive
physical precision, all sufficiently large required cutoffs admit a
regular mass with smaller `N`-scaled original mass, together with the
actual selection or effective data needed by the chosen construction.
The particular bound `|mathfrak m_N|<N^-2` is sufficient but stronger
than necessary. Exact roots, uniqueness, a nonzero tuning slope, bounded
mixing, an entire determinant-free cap, a physical gap and a nonzero
odd continuum limit are not added requirements.

Mass differentiation must retain the original even scalar insertion
`Sigma=(1/2) sum_x lambda_x^T C lambda_x`, all current source derivatives,
Pfaffian scores and normalization. For the normalized numerator,

\[
\partial_m(P/Z_N^2)
=Z_N^{-2}\partial_mP+2(P/Z_N^2)\langle\Sigma\rangle.
\]

The last term vanishes at an established exact numerator zero; it cannot
be dropped throughout an uncertified candidate bracket. A positive
current normalization may be used only with its complete derivative.
Changing a background-sign argument into an integrated probability
argument is invalid when the complete functional is signed.

Finally, PR 209's generic common-factor theorem remains conditional on
the missing connected actual endpoint signs and permits exceptional
couplings. It does not prove the needed statement at `beta_N=4 log N`.
The current task must exclude or handle the actual prescribed exceptional
parameters if it uses that route. No claim from parallel PR 210 is
imported or modified in this audit.

## 5. Current disposition

No new candidate mass, actual integrated endpoint value or complete
prescribed-coupling residual family has yet been supplied for review.
The current disposition is therefore zero new completion credit.
The audit will assess any new frozen calculation at its actual physical
domain and cutoff quantifiers; no new criterion is introduced.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/fixed_acceptance_31`.
