# Auxiliary search intervals and the direct physical residual alternative

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Distinct reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_new`.
Issue149, task `cliff40-15`, original Wilson–Majorana route.
Research input: `921a1441fc3c99e454e96e083ce8881ceb7313ac`, PR239.
Canonical scoring input: PR262 head
`62730ff0206b84aa915a358827b7b88c0dc86755`, ledger blob
`054ebaff99a26dfeb422657887209afeaa043915`, unchanged map `1.5.0`.

This is a new, bounded scope audit, not a replacement of the frozen
[original quantifier audit][previous-audit]. It tests the proposed
heavy-negative endpoint and identifies what a different complete residual
proof would have to supply. No prospective physical existence lemma is
authored or accepted here. The tail calculation below is a reviewer
countercheck obtained directly from an inherited coefficient estimate.

The live Issue149 and its comments were reread. The issue is open and
assigned to `lbotao399-stack`; no reassignment or remote write was made.
Current-main `AGENTS.md` and `n1/AGENTS.md` retain blobs
`f09252b7a1c1360df61453a508846a3ccd033fe7` and
`5efce59c0aca3b59c59d8708c23d299310c2145a`.
The canonical workflow has blob
`7586399206bc99972c833f4201fedf31ccc46831`; its complete-leaf and
separate-review requirements remain in force. Older coordination and
Issue-comment score snapshots do not supersede the later pinned ledger.

\[
\frac{203}{5}-\frac{1012}{25}
=\frac{1015-1012}{25}=\frac3{25}
=\underbrace{\frac1{25}}_{\mathrm{B08.3.3}}
 +\underbrace{\frac2{25}}_{\mathrm{B08.3.5}}.
\]

The requested 40.60 would therefore follow from complete acceptance of
these two remaining atoms, with no additional parent award. This audit
supplies neither atom and leaves the reviewed score at 40.48.

## 1. The lower search side is not itself the critical-mass cap

The literal B08.3.3 statement in the [canonical ledger][ledger] requires
a strictly negative complete original physical numerator at the declared
lower side of every required search interval. B08.3.4 requires its positive
upper side on exactly the same construction family and paired intervals.
These statements constrain the sign of the numerator and the ordering
of the search sides. They do not independently require a negative bare
mass, the particular lower mass `-1/2592`, or that both auxiliary endpoints
lie in the eventual critical cap.

The currently accepted [common manifest][manifest] declares

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
g_N^2=1/\log N,\qquad \beta_N=4\log N,
\]

\[
\left[-\frac1{2592},\,
1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}\right].
\]

It proves only the positive upper side. A new negative-side theorem may
use another lower side if a new explicit common declaration and proof
verify the whole revised interval for both sign claims. The existing
positive-point theorem can be reused at its same upper mass; changing
the lower side does not alter that pointwise positive estimate. Such an
application must preserve the earlier frozen packet and record the new
interval and its verified domain, rather than silently treating the old
manifest as if it already declared the new lower side.

The inherited [positive-endpoint proof][positive], equation (17), gives
the original signed partition bound

\[
Z_N(m,\beta_N)\ge
\left[\frac{(1+m)^6}{576^4e^3\beta_N^6}\right]^{N^4}>0
\qquad(m>-1).
\]

Consequently a different actual lower mass greater than `-1`, ordered
below the accepted upper mass, has an available common normalization
and continuity domain. This does not give its numerator sign. At or
below `-1`, the displayed theorem cannot supply a verified interval;
continuation there needs a new actual normalization/domain argument.
A raw polynomial is defined there, but that alone does not establish
the required normalized physical law on a crossing interval.

None of this changes B08.3.5. An actual critical or controlled-residual
witness must still satisfy the original cap

\[
|m_N|\le1/2592,
\qquad \widehat\delta_N(m_N)\ne0.
\]

The coupling is the same fixed `K0=1` for every cutoff and both sides.
Selecting a different coupling for a finite prefix, omitting odd multiples
of three, or retaining only a subsequence would not prove this declared
family. A finite prefix may use a different proved sign calculation at
the same coupling. There is no separately prescribed output coupling in
the accepted manifest; no additional output-coupling equation is imposed
by this audit.

## 2. The heavy negative tail has the wrong numerator sign

The inherited exact degrees and highest coefficients are [positive],
equation (5):

\[
\deg_m P_N=12N^4-2N/3,
\qquad
\deg_m\widehat\delta_N=12N^4-2N/3-1.
\]

The first degree is even for every admitted cutoff, the second is odd,
and both highest coefficients are strictly positive. Thus the negative
heavy tail cannot be inferred to have a negative numerator.

More precisely, the complete lower-coefficient sum in that proof is less
than `512*24^(12N^4)`. Its absolute bound is unchanged when the mass is
negated. Apply exactly its displayed leading-term domination to positive
`m` at least its explicit `m_N^+`. Even parity gives

\[
P_N(-m)\ge
\frac{288m^{12N^4-2N/3-1}}
 {N^{192N^4}(416\log N)^{4N/3}}>0.
\]

Odd parity gives the different conclusion

\[
\widehat\delta_N(-m)\le
-\frac{288m^{12N^4-2N/3-2}}
 {N^{192N^4}(416\log N)^{4N/3}}<0.
\]

These are consequences for the original raw polynomials. No normalized
physical domain at these large negative masses is inferred. Even if
that domain were independently verified, a negative quotient caused
by a negative determinant would not be the negative numerator required
by B08.3.3. The numerator is positive at both heavy tails. Polynomial
nonconstancy and opposite determinant signs therefore give no negative
numerator endpoint or critical-cap witness.

## 3. A complete residual proof need not use electric dominance or exact roots

The ledger's final alternative-proof clauses explicitly preserve all
complete original B08.3 proofs, including a controlled-residual
construction without either sign child, exact roots, uniqueness or an
electric/magnetic comparison. Such a complete proof would discharge both
remaining leaves with their original total weight `3/25`.

The already proved [scalar certificate][scalar], equation (3), provides
the exact test. For the original positive physical precision `eta`,

\[
P_N(m)^2-\left(\frac{\eta}{N}\right)^2
\widehat\delta_N(m)^2<0
\]

is equivalent to

\[
\widehat\delta_N(m)\ne0,
\qquad
N\left|\frac{P_N(m)}{\widehat\delta_N(m)}\right|<\eta.
\]

Strict scalar negativity already proves the denominator is nonzero.
It needs no independently imposed lower threshold for that denominator.
Every product is still a product of the separately integrated complete
original amplitudes. The identity does not permit replacing those
products by an expectation on one shared gauge history.

What would suffice is an actual-model theorem that for each positive
physical precision, all sufficiently large required cutoffs admit a mass
in the original cap satisfying this strict inequality, together with
the choices or selection data actually used by the construction. A direct
physical residual bound could prove this without any numerator zero.
The finite prefix needs regular original-cap choices; the inherited
nonzero determinant polynomial and constructive regularity already supply
that existence. It need not satisfy every later arbitrarily small target.

The accepted complete-current estimate controls its declared current
normalization. Converting a prospective bound for `P_N-m*delta_hat_N`
into a physical mass statement still requires its exact original
determinant and the factor `N`. An absolute error tending to zero, or a
current-normalized error tending to zero, is insufficient by itself.
The additive mass cancellation cannot be replaced by the bare statement
`m_N` tends to zero.

The scalar certificate's witness search halts exactly when its strict
target has a witness. Its correctness is already proved; actual physical
witness existence is the missing estimate. Repeating that conditional
search or writing another selector does not provide the existence theorem.

## 4. The inherited common-zero alternative is weaker than electric dominance

The [common-zero theorem][common-zero], equations (11)–(13), proves on
the original cap that an actual numerator zero is regular precisely when
the complete mixed response pair `(tau_1,tau_2)` is not zero. Thus any
valid proof of that nonvanishing at a supplied actual zero would suffice
for admissibility; the previously proposed electric self-response bound
is only one possible sufficient method.

Even regularity of the limiting zero is not universally required for
an allowed residual construction. Section 4 of the same inherited
theorem treats an actual common zero at which the numerator's vanishing
order is strictly greater than the determinant's. At nearby regular
points the original mass quotient then tends to zero. Such a point is
not itself an admissible root, but its nearby regular masses can provide
arbitrarily small residual witnesses at that cutoff. The mixing quotient
has a genuine pole toward the excluded point; B08.3 does not add a
uniform bounded-mixing condition that would discard these witnesses.

Accordingly, a theorem supplying either regular zeros or these removable
mass-quotient zeros for every sufficiently large admitted cutoff would
be an admissible existence route. It must prove those actual zeros and
their relevant orders in the original cap at `beta_N=4*log(N)`. The
existing classification of hypothetical zeros proves none of their
existence. A complex root, an out-of-cap root, an equal-order removable
nonzero quotient, or a genuine mass pole does not supply this conclusion.

No fixed convergence rate, uniform determinant margin, nonzero tuning
slope or computable tail threshold is added to the criterion. A proposed
algorithm must nevertheless justify its claimed termination and any
precision schedule it uses. An eventual nonconstructive existence proof
must not be relabeled as a total executable algorithm. Conversely, the
absence of an explicit uniform computation-time bound does not invalidate
a correctly stated nonconstructive existence proof of the allowed limit.

## 5. Review disposition

The literal common-interval requirements leave room for another actual
lower endpoint, but the complete heavy-tail calculation gives the wrong
numerator sign. The exact scalar residual test and the inherited local
zero classification leave room for a complete proof without electric
dominance or exact regular roots. Their missing input remains an actual
original-field existence or sufficiently strong residual theorem, not
an administrative choice or a finite algebraic identity.

No criterion, weight, normalization or field family has changed. No
scientific score is updated, and the earlier accepted positive endpoint
and frozen quantifier review remain intact. This scope audit will be
kept separate from subsequent distinct reviews of the authors' proposed
scientific results.

[ledger]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/62730ff0206b84aa915a358827b7b88c0dc86755/n1/milestones/ledger.json
[previous-audit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/921a1441fc3c99e454e96e083ce8881ceb7313ac/n1/research/cliff40_20261126/15/b08_actual_tuning_20261201/reviews/unchanged_tuning_quantifiers_audit.md
[manifest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/921a1441fc3c99e454e96e083ce8881ceb7313ac/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/construction_manifest.json
[positive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/921a1441fc3c99e454e96e083ce8881ceb7313ac/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/mass/complete_heavy_mass_polynomial_margin.md
[scalar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/921a1441fc3c99e454e96e083ce8881ceb7313ac/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/original_scalar_residual_certificate.md
[common-zero]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/921a1441fc3c99e454e96e083ce8881ceb7313ac/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/original_ward_common_zero_geometry.md
