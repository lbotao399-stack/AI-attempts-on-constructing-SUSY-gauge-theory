# Distinct review of the negative-mass square, conditional selector and source-kernel diagnostic

1 December 2026, Asia/Shanghai. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_new`. Issue149, task `cliff40-15`,
original Wilson–Majorana route. This is a distinct internal AI review,
not external human refereeing or proof-assistant verification. The
reviewer did not author these prospective scientific results.

**Disposition: accept the stated bounded results only.** The unconditional
operator inequality, complete linear-source cofactor sewing, retained
two-history and open-boundary defects, conditional total selector, and
exhibited source-annihilated kernel vectors are supported at their stated
scopes. No actual negative numerator supplier or admissible original
critical/residual sequence has been established.

The mathematical input is PR239 commit
`9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`, tree
`5781a42cae9591be109955d27a4f18e8b06a3f0b`. The current assessed input is
the separate scoring PR262 at
`62730ff0206b84aa915a358827b7b88c0dc86755`, ledger blob
`054ebaff99a26dfeb422657887209afeaa043915`, unchanged map `1.5.0`.

\[
\text{reviewed input}=\frac{1012}{25},\qquad
\text{new completion credit}=0,\qquad
\text{reviewed output}=\frac{1012}{25}=40.48.
\]

The earlier [unchanged-quantifier audit](unchanged_tuning_quantifiers_audit.md)
remains unchanged. In particular, the original critical cap, the fixed
coupling `g_N^2=1/log N`, all required `3|N, N>=36`, complete physical
sources, and original `N|P/hat_delta|` limit remain in force.

## 1. Negative-mass square: full operator calculation

Reviewed [the complete negative-mass note](../negative/complete_negative_mass_square_and_source_sewing.md),
authored by `/root/endpoint_structure`, including its final sections 6–7.

The complete Wilson-square expansion is inherited from equation (11) of
`negative_mass_complete_gap.md`, immutable blob
`6a2012ae93f30c1b2f22b557c3d12ce74d29c320`. Its positive-completion
method and smooth-field negative-mass gap are also prior results.
The final note explicitly attributes them. The additions reviewed here
are the reciprocal-mass identity, the unconditional weighted commutator
inequality, polynomial linear-source sewing, and retained mixed-history
and open-boundary defects. The inherited square and gap receive no new
novelty or completion credit.

The reciprocal-mass identity follows directly from

\[
D_W(m)=D_W(-1)+(1+m)I,
\qquad
(1+m)D_W\!\left(-\frac{m}{1+m}\right)
=(1+m)D_W(-1)+I.
\]

Expansion of the two adjoint products gives the note's equation (2),
with coefficient `-m(m+2)>0` for `-1<m<0`. This is an identity at the
same full gauge field. At the lower cap its comparison mass is exactly
`1/2591`, which is outside the original upper cap `1/2592`. The final
note correctly forbids importing a cap-restricted positive-mass theorem
at that auxiliary mass without checking the theorem's domain.

I independently checked the entire square in equations (4)–(7).
The same-direction identity

\[
L_\mu^2-(\nabla_\mu^c)^2=2L_\mu
\]

cancels the corresponding linear Wilson terms. The six remaining
anticommutators are not assumed positive. Their symmetric completion
retains both positive forms and every ordered commutator error.
The Clifford error in each plane contains all four oriented shift
commutators with the displayed coefficients.

The exact four-spinor coefficient calculation is

\[
\begin{aligned}
&\left(\epsilon\gamma_\mu-\eta\gamma_\nu
       -\epsilon\eta\gamma_\mu\gamma_\nu\right)^\dagger
 \left(\epsilon\gamma_\mu-\eta\gamma_\nu
       -\epsilon\eta\gamma_\mu\gamma_\nu\right)\\
&\qquad=3I-2(\epsilon\gamma_\mu+\eta\gamma_\nu),
\qquad
(\epsilon\gamma_\mu+\eta\gamma_\nu)^2=2I.
\end{aligned}
\]

Its norm is `1+sqrt(2)`. The Wilson completion has coefficients
`1,1/2,1/2,0` on the four oriented commutator norms in each plane.
Thus the two full error constants are

\[
\sqrt{6(1+1/4+1/4)}=3,
\qquad
\frac{(1+\sqrt2)\sqrt6}{2},
\qquad
3+\frac{(1+\sqrt2)\sqrt6}{2}<6.
\]

For a full test field, Young's inequality with norm coefficient `m^2/2`
converts the resulting error coefficient `6[-m(m+2)]` into precisely

\[
18(m+2)^2
\sum_{\mu<\nu}\sum_{\epsilon,\eta=\pm1}
[T_\mu^\epsilon,T_\nu^\eta]^\dagger
[T_\mu^\epsilon,T_\nu^\eta].
\]

No term on the right of equation (11) has the wrong sign on `-1<m<0`.
All four spinor positions and all 24 oriented commutators remain.
Summing arbitrary full source columns and applying Cauchy to their
Hilbert–Schmidt norms introduces no column-count factor. At the
original lower cap, the constants are exactly

\[
-m(m+2)=\frac{5183}{6718464},\qquad
18(m+2)^2=\frac{26863489}{373248},\qquad
\frac{m^2}{2}=\frac1{13436928}.
\]

This proves an inequality with a retained curvature penalty. It is not
a negative-mass Dirac gap after that penalty is deleted.

## 2. Source sewing, independent histories and the temporal boundary

The cofactor equation (13) has the correct original charge orientation.
At an invertible background,

\[
(CD_W(m))^{-1}=D_W(m)^{-1}C^{-1}.
\]

Multiplication by the original Pfaffian ratio gives exactly the full
two-gluino cofactor polynomial. Multiplication by `D_W(m)` gives the
right side of (13); polynomial continuation proves the identity on
every singular stratum. Unitarity of `C` and invariance of the
Hilbert–Schmidt norm under transpose then give (14).

The final note correctly restricts this sewing statement to the full
linear columns `F(U)lambda` and their two-gluino cofactors. It does not
assert estimates for the cubic Ward insertion or its four- and six-gluino
minors. In particular, the squared Pfaffian/cofactor integral in (14)
is not the original one-Pfaffian current density, and it is not either
of the two independently integrated products defining P.

The independent-history identity (16) is exact: expand the two ordered
matrices at their respective gauge histories about `D_W(-1)`. Its
Hermitian part retains the negative mismatch

\[
-\frac12
[D_W(-1;U)-D_W(-1;V)]^\dagger
[D_W(-1;U)-D_W(-1;V)].
\]

Within-history plaquette estimates do not remove this term. The note
also retains the antisymmetric ordered cross term and the actual
link-dependent source/sink rows. It asserts no identification of that
polarization with the orientation of the original physical numerator.

I checked the open-cylinder corrections independently. A temporal shift
with the seam removed is a partial isometry. Its missing incoming and
outgoing boundary terms give (18) and the nonpositive temporal-hop
square (19). The symmetric Wilson completion gains exactly

\[
\frac12(I-T_0^\dagger T_0)L_\nu,
\]

because a spatial hop commutes with the temporal boundary multiplication.
The open inequality must therefore retain the positive left-hand
boundary term (21) and the additional positive right-hand completion.
The final note correctly declines to identify these matrix statements
with a coherent half-cylinder Grassmann kernel. Such a kernel has its
own ordered boundary variables, hopping contacts and independent gauge
integrations, which are not supplied by the whole-cylinder cofactor.

During review I found that the first verifier draft reversed the
temporal shift as part of its purported second physical gauge history
on the `2^4` fixture. With the fixed antiperiodic forward-shift convention,
that reversal puts the seam sign on the opposite row and would require
a color transport of determinant minus one. The author corrected the
fixture to retain the temporal shift and reverse spatial shifts only.
The corrected second history is representable by original inverse
spatial links at the neighboring sites, and its mismatch is explicitly
nonzero. The general analytic identity was unaffected. The final
checker also emits its receipt to standard output without rewriting
the committed receipt.

## 3. Rootwise electric margin and the complete conditional selector

Reviewed [the selector note](../residual/rootwise_electric_margin_and_total_selector.md),
authored by `/root/signed_estimate`. It explicitly attributes the
electric/magnetic comparison and common-zero magnetic excess to the
inherited derivative-Gram theorem, equations (25)–(27a). These are
supporting inputs, not newly awarded physical conclusions.

The exact current identities give

\[
G_+\delta-c_1P/Z_N^2=-W\tau_1,
\]

\[
-2\tau_1=G_+
-\partial_0^c\langle\chi^E,\chi^E\rangle_t
+\partial_0^c\langle\chi^B,\chi^B\rangle_t.
\]

Here `G_+`, `W` and the complete source forms have their inherited
definitions in the note. All normalization powers agree with the
original `hat_delta=Z_N^2 delta`. At an actual numerator zero, the
specified electric selfresponse at least as large as the magnetic
selfresponse gives

\[
\delta\ge W/2>0,
\qquad
\widehat\delta\ge Z_N^2W/2>0.
\]

This is a sufficient rootwise condition. The note establishes neither
the root nor the comparison at any physical mass. A common zero instead
has magnetic selfresponse equal to electric selfresponse plus `G_+`.
That is fully compatible with the strictly positive derivative Gram.

The inherited conditioning algorithm supplies a rational positive
`wronskian_lower` on the independently fixed cap/coupling rectangle.
The actual partition floor gives the following computable reference
quantity below the raw determinant at a root with the stated margin:

\[
\frac{\mathtt{wronskian\_lower}}2
(2^{63}N^6)^{-2N^4}.
\]

The published raw complex-mass bound is for P and the raw determinant
themselves. Since `15+1/2592<16`, Cauchy's formula on the radius-15
disk gives

\[
|\partial_mP|,|\partial_m\widehat\delta|
\le\frac{288}{15}24^{12N^4}
=\frac{96}{5}24^{12N^4}
<32\,24^{12N^4}.
\]

I independently recomputed the cell and error budgets. The cap width is
`1/1296`. Dividing it by the unrounded quantity in equation (12) gives

\[
\frac{\eta\,\mathtt{wronskian\_lower}
      (2^{63}N^6)^{-2N^4}}
     {512N\,24^{12N^4}}.
\]

This is exactly `eta/(8N)` times the reference denominator quantity
divided by `32*24^(12N^4)`. Taking the ceiling only decreases the grid
spacing. Both cap endpoints are retained. The prescribed raw evaluation
error is `eta/(16N)` times the same reference quantity.

After paying once for approximation error and once for the certified
interval width, the numerator upper bound is `eta/(4N)` times that
quantity and the determinant lower bound is `1-eta/(4N)` times it.
For `0<eta<=1` and the admitted N, the denominator is at least three
quarters of the reference quantity, and the certified scaled quotient
is at most `eta/3<eta`. The physical coupling remains exactly
`4 log N`, enclosed by the inherited rational evaluation engine.

The finite good-branch search is now fully specified: use exactly the
displayed ceiling of cells and inspect them in increasing mass order.
If it fails, the fallback uses the stated `12N^4-2N/3` distinct rational
cap points. This is one more than the exact determinant degree
`12N^4-2N/3-1`. At least one determinant value is nonzero. Simultaneous
evaluation at errors `2^(-k)` eventually certifies one; first successful
stage and smallest index specify the returned point. Thus the combined
selector is total at every admitted cutoff, with no assumption of a
small residual on its fallback branch.

The final implication is valid without knowing a tail threshold:
**if** every sufficiently large admitted cutoff has an actual cap zero
satisfying the rootwise electric comparison, running the selector with
`eta=1/N` yields

\[
\widehat\delta_N(m_N)\ne0,
\qquad
N|P_N(m_N)/\widehat\delta_N(m_N)|<1/N\longrightarrow0.
\]

The good branch then succeeds throughout that tail; the total fallback
covers its finite prefix. This stronger output rate is a consequence
of the stated rootwise premise, not a new acceptance requirement.
The existence of those physical roots and margins is precisely the
unproved premise. No admitted physical search has been executed.

## 4. Complete source on the exhibited negative-mass kernel

Reviewed [the source-kernel diagnostic](../residual/complete_source_on_negative_mass_kernel.md),
also authored by `/root/signed_estimate`, with the independent discovery
of the kernel by `/root/endpoint_structure` disclosed.

The constant fundamental links are unitary with determinant one on
the whole stated negative cap. The spatial adjoint sine satisfies

\[
(-2m-m^2)=-2m(1+m/2)>0.
\]

The temporal adjoint phase cancels each displayed antiperiodic Fourier
phase, including at the seam. The full Wilson term on each test field
is `-m` times the field; its skew part is the displayed spinor matrix
`i gamma_1-gamma_2`, or the corresponding opposite-phase matrix.
Each has rank two on the complete four-spinor space. These facts give
two independent full spinors at each of the two original phases.
They are actual test vectors of the full lattice matrix, not a
replacement field or restricted integration domain.

All 24 ordered clover leaves yield exactly the six planes in (8).
In particular, the magnetic curvature is nonzero, while its color
contraction with each exhibited field is zero. The electric row is
the same rank-two annihilating spinor expression as the skew term.
Consequently every output of the electric, magnetic, full-current,
T0 and S0 rows vanishes on every exhibited kernel vector.

The diagnostic refutes a configurationwise full Dirac gap on this
negative cap. It does not refute a physical-source estimate: these
particular null vectors are annihilated by the complete source rows.
The final wording expressly avoids classifying every kernel vector at
these backgrounds. It makes no assertion about their Haar-integrated
weight, physical readout signs, cubic defect or higher source minors.

## 5. Symmetry does not supply the missing physical comparison

I separately read the complete physical parity theorem, blob
`6d8373c070adf27d77abc49aa21d84881773df31`, and the complete derivative
Gram theorem, blob `49fd560fd968239f5afb3151bdc0604fcf739097`.
Both original electric and magnetic columns transform by the same
`i gamma_0` under spatial parity and obey the same coherent adjoint.
Their same transition lies in the same retained gamma-zero class.
These identities give no sign for the electric/full-current overlap.
Interchanging a temporal and spatial axis would change the original
periodic/antiperiodic spin structure.

Nor does the bare Clifford contraction of electric and magnetic
two-forms replace their complete derivative thermal Gram. The latter
contains the original propagating density and ordered source maps.
The inherited strict Gram theorem explicitly permits `tau_1=0` with
strict magnetic excess. Neither that positivity nor the known
reflection identities proves the rootwise premise of section 3.

## 6. Exact replays, provenance and concurrent work

Independent reviewer commands, run with Python 3.12.14 from the
repository root:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_actual_tuning_20261201/negative/verify_complete_negative_mass_square_and_source_sewing.py
python -I -B n1/research/cliff40_20261126/15/b08_actual_tuning_20261201/residual/verify_rootwise_selector_and_source_kernel.py --check-receipt n1/research/cliff40_20261126/15/b08_actual_tuning_20261201/residual/verification_receipt.json
```

The first output was captured outside the packet and compared byte for
byte with its committed receipt. The second performs that comparison
internally. Both final replays passed. There are `2+2=4` primary
scientific groups; source hashing, internal assertion counts and
reviewer replays are not additional method groups.

The negative verifier checks the full 192-coordinate noncommuting
thermal and open fixtures, all 24 nonzero oriented commutators in each,
the corrected independent-history mismatch, and the full twelve-coordinate
mass-polynomial Pfaffian/cofactor sewing with all four source outputs.
The residual verifier checks the exact selector algebra and constants,
plus the constant-link kernel/source formulas with all six planes,
four leaves per plane, both antiperiodic phases and all 80 output
equalities of the five rows on the four exhibited test vectors.
No small fixture proves a required-cutoff physical mass value; the
analytic derivations supply the stated all-cutoff identities.

All fourteen residual-registry source blobs and the three additional
negative-note source blobs were checked independently against GitHub
at their declared immutable commits. Their local bytes, SHA-256 values
and Git blobs match the registries: seventeen unique scientific inputs
in total. The third additional negative input is the inherited
negative-mass gap theorem identified in section 1. No index-inventory
placeholder was used as scientific evidence.

Concurrent commit `31cc8c9a50e61f7600698321b1e02dbf3149d223` appeared
on PR239 during this review. GitHub comparison confirms it is one
commit ahead of the mathematical input and changes its separate
magnetic-envelope packet, workflow, discussion and index, with no
ledger/assessment change. I read its README, determinant consequence
and period36 obstruction for overlap/scope. Its determinant equation
(9) uses the same inherited rootwise identity; that identity receives
no new credit here. Its conditional magnetic envelope and fixed-period
weak-coupling obstruction do not establish or contradict the missing
premise of the present selector. Its files remain untouched. This
review does not re-certify or re-award that separate packet.

The reviewer requested the explicit deterministic selector order,
accurate inherited-result attribution, the auxiliary-mass domain
caveat, the higher-fermion scope clarification and the temporal-fixture
correction. These are disclosed review contributions. The scientific
arguments and checker implementations remain attributed to their
named authors.

## 7. Frozen artifact bindings and acceptance boundary

The companion [review receipt](negative_mass_and_selector_review_receipt.json)
binds all nine reviewed proof/checker/receipt/registry artifacts by
repository path, byte count, SHA-256 and Git blob, and binds this
mathematical review separately. It does not attempt to hash itself.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| negative/complete_negative_mass_square_and_source_sewing.md | 18574 | 267daf70927b439e3a3f761bf641b276c5e2eeeafd45c41dde5cad8315765f2a |
| negative/verify_complete_negative_mass_square_and_source_sewing.py | 18307 | 8a2423c8bf7c4367a0569003f45313c3f61d49b4beda49f97847c70b7b92ecca |
| negative/negative_mass_square_and_source_sewing_receipt.json | 3169 | 44f560554cc26cd58c8f1c1ca7f810b9b912a58fb2ba052d49c87f5a2903b69a |
| negative/inputs/retrieved_pins.json | 2765 | 5b511a15e4e4ae5d65c957bc2731fd64e567d080d0448afa840ae3542e650ac2 |
| residual/rootwise_electric_margin_and_total_selector.md | 10795 | 5504970644c06bd14f4db2c206756f6323d66245831b0903be8bb8e1a97a8d96 |
| residual/complete_source_on_negative_mass_kernel.md | 6662 | 3295ac4670dd267cf0bd3f8411b0556616883fd36eba012a3d57271fe37fd164 |
| residual/verify_rootwise_selector_and_source_kernel.py | 16532 | c2b5de641e905f9ff38f3838b298bf5786c4b0cc5a58c8aefd0fee105ec59e8c |
| residual/verification_receipt.json | 5788 | 2414e83c5a03a77879264d636add2360028a7c2b0634bcfdb43aadab1baeba79 |
| residual/source_registry.json | 6544 | 8ccf9197e8b73f5f8c6b12168eb474bbdfde577ef35a122a3470b37fc2ef0610 |

The unchanged B08.3.3 and B08.3.5 remain open. The operator curvature
penalty has not been controlled in the actual source-weighted reflection
law; the complete physical numerator has not been signed at the
negative side; and the selector's eventual rootwise premise is unproved.
There is no basis to award either leaf or their parent. B08.4, B08.5,
all unrelated Wilson leaves, native route records, every original
criterion and weight, and the previous positive-endpoint acceptance
retain their existing statuses.
