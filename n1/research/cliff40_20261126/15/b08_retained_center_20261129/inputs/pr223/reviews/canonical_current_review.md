# Nonauthor review of the complete electric column and signed remainder bounds

Human operator: Li Botao. Reviewer: `/root/acceptance_audit`, ChatGPT,
GPT-6 Astra Pro. This is a distinct internal AI scientific review, not
external human refereeing or machine-checked analytic proof. The reviewer
did not author the submitted proofs. This review binds the exact packet
files in `canonical_current_review_bindings.json`.

## Verdict and exact scope

**Accepted at the stated analytic scope, with zero completion credit.**
The submitted argument establishes the improved complete electric column
estimate, its graph estimate, and the complete-current rates four and
fifteen from the explicitly pinned source and thermal premises. I found
no remaining mathematical gap in those submitted conclusions after the
individual-generator and scalar-connection corrections described below.
The signed retained numerator, its determinant, and an admissible tuned
mass sequence are not determined.

The primary application reviewed is
`complete_electric_column_and_cut_rate.md`, SHA-256
`f7b38ab22d1e7cd7c3c248b7177aae3bf4f4b0e5e779c2b30e856bf2e75577cb`.
Its coefficient input is `gaussian_electric_locality.md`, SHA-256
`e2af44d46247083b0eca12eea828c3d1a2482d5fa36dad9db1c792b4608ffa6f`;
its differential input is `odd_differential_lemma.md`, SHA-256
`654e61049a0b1669e537eb3681d06b5dc5e8df21b2949697f7dbf9be3b9b6b6a`.
The other exact hashes, including the corrected README, are in the binding
record. These findings do not automatically apply to future edits.

The regulator remains the original Wilson–Majorana construction,
`3|N`, `N>=36`, `beta=4 log N`, at the actual cut `t=N/3`.
The forest interval is

\[
\max\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\]

On that interval the electric squared thermal column is bounded by `CV`;
on the full cap `|m|<=1/2592` its bound is `CV(1+V/beta^2)`, with the
original `V=N^3`. The complete-current negative-logarithm upper rates
at speed `N log N` are respectively four and fifteen. Both are uniform
asymptotic statements. Neither supplies a numerical onset or a new bound
for the least eigenvalue over all complex electric–magnetic mixtures.

## 1. Immutable sources and their permitted use

I checked all fifteen source-registry records against independently
retrieved, nontruncated Git trees at direct parent
`673c63e3422c158c5b1def06541a77e08d8e5579` and forest input
`9b2b66c2bf155a6590552a8bd86e509806048b42`. I then recomputed each local
Git blob using its actual byte length and contents, and its SHA-256.
All fifteen match. The source verification is recorded separately in
`canonical_current_verified_sources.json` and is provenance verification,
not fifteen additional scientific calculations.

In particular the actual canonical density, the local commutator witness,
the two-arc rectangle comparison, forest and full-cap kinetic moments,
local-test inverse moments, and the absolute signed cofactor tail are
present at their pinned scopes. The canonical density is the exact source
`local_mass_sources.md`, Git blob
`e6b20fe67c6b3eb77cd533cd5a42bbae62d88544`; its scalar determinant factor
is retained. The current-floor input is the complete four-output source,
not an electric or magnetic substitute.

This review rechecks the uses and calculations needed here. It does not
claim to replace the repository's entire prior analytic dependency tree.
The later tip of the forest branch is not an input to this proof.

## 2. Uniform locality and the complete Gaussian connection

The original nearest-neighbor matrices give `B_m>=2591/2592`,
`||B_m||<8`, and `||A_can||<=3`. The triangular factorization and its
inverse therefore give the one-particle bounds `1/128<=S<=128`.
The spatial weight calculation is valid for periodic shortest-path
distance and both signs of the weight. In particular,

\[
(6\cdot9\cdot5+4\cdot24\cdot5+4\cdot8\cdot6)2^{-20}
=942\,2^{-20}<2^{-10}.
\]

On the stated rectangle the unweighted resolvent bound is 256, and the
perturbed weighted bound 512 follows by its convergent Neumann series.
The rectangle avoids zero and the branch cut; its length and analytic
function bounds justify the displayed zeroth- and first-derivative
constants. The second derivative retains both resolvent orders and the
ordered second derivative of the inverse. There are at most 64 expanded
products, at most three resolvents, and at most eight additional bounded
triangular or inverse factors in a product. The conservative estimate
`64*259*64*512^3*16^2*45^8<2^100` suffices for the submitted second
derivative constant. The two possible link-anchor orders are retained.
The periodic spatial sums are bounded by the corresponding infinite
lattice sum; their constants do not grow with the volume.

Differentiating the actual Gaussian conjugation gives the ordered
connection action `(D_e S^(1/2))S^(-1/2)` and its reversed adjoint action.
I checked the sign and order in the trace-zero quadratic reconstruction
(13a). Its CAR commutator is the given one-particle action; its full Fock
trace is zero. Entrywise summability of the anchored coefficients bounds
its Fock operator norm without a Fock-dimension factor. The coefficient
and derivative scopes in the note are sufficient: two derivatives of
the principal linear rows, one derivative of the connection, and the
undifferentiated complete lower terms. Pairing blocks remain included.

The exact primitive (12) retains the linear and cubic density contacts.
Its scalar connection cancels as stated. For the later thermal
derivative estimate, where that scalar does not cancel, Section 5
correctly computes it separately from the full determinant:

\[
\det_{\rm Fock}F_m^{\rm can}
=(\det B_m)^{2^{q-1}},\qquad q=6N^3,
\]

\[
\frac1{2^q}\operatorname{Tr}_{\rm Fock}
\left[(F_m^{\rm can})^{-1/2}D_e(F_m^{\rm can})^{1/2}\right]
=\frac14\operatorname{tr}(B_m^{-1}D_eB_m),
\qquad
\left|\frac14\operatorname{tr}(B_m^{-1}D_eB_m)\right|
\le\frac14\,12\cdot2\cdot4=24.
\]

The pairing factors have determinant one, and every one-particle
eigenvalue occurs in exactly half of the full exterior basis. This is a
determinant derivative, requiring no commutation of the density with its
derivative. The scalar is real. Four spatial plaquettes give the original
gauge half-density contribution bounded by `beta` per elementary
generator. The resulting complete connection bound is uniform in the
volume and the whole mass cap.

## 3. Odd differential estimate

I independently expanded the formal adjoint and verified the divergence
identity (4) of the odd differential lemma. All four lines are needed:
the scalar principal Gram term, first coefficient derivatives, same-link
Lie brackets, and the ordered second coefficient derivative. Moving the
principal coefficient derivative into divergence form gives exactly the
submitted first-order line, including its signs.

The scalar matrix `{B_e^dagger,B_f}` is a positive semidefinite Gram
matrix of complete creation and annihilation coefficient rows. The
locality bounds supply its uniform absolute Schur bound and both summed
derivative hypotheses. Integrating its quadratic form therefore bounds
the principal term by the actual sum of Haar derivative energies, even
when those derivative vectors are correlated. With the constants defined
in the submitted lemma, the remaining estimates give exactly

\[
\begin{aligned}
\|Q_0\psi\|^2+\|Q_0^\dagger\psi\|^2
\le{}&(b_{\rm CAR}+1)\sum_e\|D_e\psi\|^2\\
&+\nu V\left[
\frac14(2bb_1+b^2c_{\rm Lie})^2+bb_2
\right]\|\psi\|^2.
\end{aligned}
\]

For the lower odd multiplication terms, disjoint canonical supports
anticommute. Restoring their exponentially summable support tails gives
the uniform row sum in (12), and hence the squared `V` bound in (13).
Scalar gauge dependence does not invalidate that algebra. Combining the
two estimates by the two-term norm inequality includes every cubic term.
The product rule for an even gauge derivative and an arbitrary local
test has the displayed order and requires no interchange of odd factors.
The smooth-core extension is controlled by these form bounds.

This is not an inference from a one-particle row norm to an unrestricted
many-input Fock row norm. The complete differential anticommutator is
the necessary additional argument and is supplied here.

## 4. Actual thermal columns and the graph norm

The application now reapplies the original polar and one-link Casimir
argument separately to every original generator. This correction is
necessary: a bound for an outgoing-plus-incoming derivative alone would
not bound either summand. The individual normalized density derivatives
and kinetic Casimirs do meet the same bounds. Combining those estimates
with the complete connection, including its scalar part, bounds the sum
of bare thermal derivative energies by `CV(1+beta)^2` on the forest
interval. The fixed tests and their derivative sums are uniformly bounded
by the same locality proof. Applying the differential estimate to actual
physical thermal inputs proves (8), including its adjoints and all
kinematic intermediate outputs.

The graph argument is separate and valid. The positive resolvent order
and its weighted integral prove the inherited first-degree graph
comparison without improperly squaring an operator inequality. The
commuting nonnegative one-link energies give `sum h_e^2<=H^2`, so the
summed kinetic Casimir estimate (10) follows. On one input energy
interval, the geometric Schur expansion is uniform on all output
eigenvalues. Combining the individual bounds in the direct sum over
links costs `sqrt(V)`, and summing input intervals with the convergent
weights `(1+j)^(-2)` proves (12). This does not assume that a bounded
entrywise Schur multiplier has a global operator bound.

Conjugating the whole derivative vector by the same polar unitary and
restoring the bounded connection proves (13). All output states remain
in the estimate. The inherited inverse-domain argument identifies the
extended form with the original differential current on the actual
test columns.

## 5. Unequal windows and the complete-current rates

For the forest case I checked the two single-tail errors and the double
tail separately. Substituting the submitted widths into (14) gives

\[
\begin{aligned}
\sqrt V e^{-J_1/2}&\le N^{-3/2}\beta^{-6},&
\sqrt V e^{-J_2/2}&\le\beta^{-6},\\
V^{3/2}e^{-(J_1+J_2)/2}&\le\beta^{-12},&
\sqrt V e^{-J_3/2}&\le\beta^{-6}.
\end{aligned}
\]

Every error divided by the original witness scale `beta^(-3)` tends to
zero. The unequal rectangle satisfies exactly the weight comparison
(16). Each matrix entry is counted at most `2 min(J_1,J_2)+2` times.
Its shorter-arc and longer-arc cost has rate

\[
\frac13\,6+\frac23\,3=4,
\]

while the second witness term, whose input is unchanged, has rate one.
The inherited signed permutation of the four adjoint rows covers the
other placement. The normalized complete-current spectral formula
includes the two boundary transfer factors, so no two-step mark is lost.
This establishes (18) for the full fixed electric-plus-magnetic current.

On the full cap the individual derivative bound gives (19). The degree
four and degree eight test tails are used with their actual inherited
powers, rather than the forest powers. With (21), the single-tail errors
are at most `C beta^(-7)`, the double-tail error is at most
`C N^(-3/2) beta^(-12)`, and the second witness error is at most
`C beta^(-7)`. Their ratios to the witness scale vanish. The first
rectangle costs rate fifteen, and the second term costs
`27/3=9`. Thus (22) follows with rate fifteen.

The proof preserves electric–magnetic interference throughout. The
claimed rates are for the complete fixed mixture; the small-electric
coefficient case needed for a uniform complex Gram theorem is expressly
outside these new conclusions. The energy decompositions estimate all
omitted tails and do not redefine the physical source or expectation.

## 6. Complete signed force and two-history consequences

The previously reviewed inventory and initial bridge are unchanged at
their bound hashes. They control the original degree-two and degree-four
coefficients, including both currents, both hopping orientations, and
the Majorana force. The full-domain Haar identity is formed before its
exact split, so a derivative of an indicator is never suppressed.

The pinned original cofactor upper rate is `-7L/2`. Combining it with
the newly proved current rate four gives

\[
4-\frac72\,2=-3
\]

for the full one-history force/current remainder at area `2N`.
The original independent-history products telescope with polynomially
bounded rows. Their absolute error has the same cofactor rate, while
division by the actual squared current costs at most eight. Hence

\[
8-\frac72\,3=-\frac52
\]

for the numerator and determinant error at area `3N` per history.
The pinned signed-vacuum comparison permits normalization by the retained
signed vacuum without changing these rates. No positivity of a raw
many-time Pfaffian or current functional is used; positivity is used
only for the actual sewn transfer norm at its proved scope.

## 7. Finite verification and unchanged acceptance

I independently reran `verify_odd_differential_lemma.py`; the output
matches the submitted receipt byte for byte. There are exactly two
primary finite algebra groups: the complete first-order identity with
all four spinor outputs and three noncommuting quaternion Haar
generators, and disjoint odd cubic locality in the full four-mode Fock
space. All three omission controls are nonzero at actual rational unit
quaternions. These checks do not verify arbitrary-volume locality,
thermal moments, asymptotic rates, or an interacting gauge integral.
The arithmetic and byte checks are recorded separately.

The corrected README now qualifies `CV` by the forest interval and
states the full-cap bound separately. Its rate table, the original
denominator, the untouched acceptance criteria, and the account of the
remaining signed integral agree with the reviewed calculation.

The score remains

\[
\frac{1011}{25}=40.44.
\]

No original numerator sign, nonzero determinant at a tuned mass, or
sequence satisfying `N mathfrak m_N(m_N,g_N)->0` follows from these
upper-error estimates. No B08.3 leaf is completed by this packet and
the requested score 40.50 has not been reached. The exact original
acceptance map remains the one audited in `input_acceptance_audit.md`.

Signed: `/root/acceptance_audit`, ChatGPT, GPT-6 Astra Pro,
distinct nonauthor internal AI reviewer.
