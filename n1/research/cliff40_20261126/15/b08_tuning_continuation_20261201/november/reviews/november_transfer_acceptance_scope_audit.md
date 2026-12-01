# November mass and current transfer: unchanged acceptance scope

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Distinct reviewer: ChatGPT, GPT-6 Astra Pro, /root/acceptance_new.
Issue149, task cliff40-15, original Wilson–Majorana route.
Scientific input: 921a1441fc3c99e454e96e083ce8881ceb7313ac.
Priority/rules input: main c926bd73b20bfa10a629bcedb10db691760f4741.
Scoring input: PR262 head 62730ff0206b84aa915a358827b7b88c0dc86755,
ledger blob 054ebaff99a26dfeb422657887209afeaa043915, map 1.5.0.

This is a distinct AI scope review of the November comparison target.
It neither proves a new physical existence theorem nor independently
rebuilds the external Lean projects. It preserves the completed Wilson
calculations and the earlier [literal acceptance audit][earlier].
The owner’s new [priority directive][priority] changes research attention;
it explicitly preserves the original criteria and awards no score.

## 1. What was inspected, and what the external review actually concludes

The fixed QCD source is commit
53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7 of
yang-mills-group/OpenAI-QCD-20261104. The updated review is commit
9b2971888b9d525431bdb398ae2cb3ac33bf28e5 of yang-mills-group/QCD.
The fixed chiral source is commit
986dd35e0c0c930b90b0cd5886fb066ff7126be0 of
yang-mills-group/OpenAI-chiral-20261115; its updated review is commit
d90e1031fbd7cd06372bf359678e60bb92065533 of yang-mills-group/chiral.
These four heads were independently resolved through GitHub.

The [QCD supplement][qcd-audit] distinguishes three results. Its finite
Wilson contact identities pass the recorded checks. The submitted theory
has a common reference calibration and actual unrescaled continuum
divergence identities. The comparison of those continuum currents with
the prescribed flavor action, including contact terms, remains unverified
by that review. This is not evidence that the full submitted theorem is
false or that its unrescaled divergence equations were merely defined by
fitting masses.

The reviewer read the complete primary Calibration, Physics,
Affina/Pearls and Plateau/Tow files, the finite contact review proof,
the selected shooting/normalization files retrieved by the mass component,
and the primary chiral Mark, Dance, Smokestack and Roll files. The claims below are
limited to those declarations and their explicit hypotheses. No local
Lean build, Comparator replay, or audit of all external dependencies is
claimed.

| Source inspected | Exact declaration or scope | Git blob |
|---|---|---|
| [QCD Calibration][calibration], lines 98–106, 143–211 | Marked/unmarked density ratio, full insertion transport, common mixing, reference level | 8302b0a7d1e41c3c48877bc86c54815501490b69 |
| [QCD Physics][physics], lines 37–122 | Actual meson labels, positive separated signals, fitted masses, original and rescaled identities | 2bccf26b1544673a163049d5a056d9cfc2b36a0d |
| [Affina/Pearls][pearls], lines 38–62 | Unrescaled identities before density rescaling | 4249771c8b2369ed69cfdbdb041cf0beffdb3243 |
| [Plateau/Tow][tow], lines 50–61 | Exact divergence coefficient and its bound against the blocked mass readings | 50a4b6b8dad00fa41d9bd3c7df430b71a93e9972 |
| [Finite contact checks][contacts] | Arbitrary spectator, exact vector response, complete axial remainder | 3c8c73e3a61e366ee2c6589d7a5f8ce943c66080 |
| [Updated QCD supplement][qcd-audit] | Finite checks versus the unresolved continuum normalization comparison | fb46c40a8b539c0feafbc8a2d1775696719f7e69 |
| [Chiral Smokestack][smokestack], lines 22–30 | Positivity on the declared buffered support class | 466da2a6ee3658581eb78247be2232defc31cde0 |
| [Chiral Mark][mark], lines 72–85 | AtSupport requires the indicated Fine parity and reflection preserves it | a95a4e57ac15a68369294eca22f9f60eadcc161f |
| [Chiral Dance][dance], lines 14–32 | Unit is even, each generator is odd, multiplication uses parity addition | b04f9c7048497349aa0651b7b79e5b0a5cf48a9f |
| [Chiral Roll][roll], lines 50–60, 113–123 | Actual/auxiliary comparison and common selected limits | 3bcde97e8e8b547f63bd181e5b976043f372de2b |
| [Chiral source trace][chiral-trace] | Restricted finite auxiliary positivity and the order of limits | 44d95df3e427a9ba807602985fcd5090dbabf61f |
| [Chiral assessment source][chiral-assessment] | Review status and reflection-positivity appendix | 522596b83cbfabb228f8975562153e1d37730bcd |

## 2. The actual QCD calibration and the admissible zero shooting target

Calibration.SectionLaws.mesons fixes the unrenormalized local bilinear
coefficients. Calibration.physical applies the common mixing map to
those labels. Calibration.Transported transports the complete marked
density along the actual run and matches its ratio to the unmarked
density near the trivial gauge field. Calibration.System.origin sets
the reference level to zero for the relevant labels. Consequently an
arbitrary current or density rescaling cannot be assumed to preserve
this specified calibration. The weighted horizons 6 and 8 label the
source construction; they are not asserted to be engineering dimensions.
[Calibration][calibration]

The source separates the following three stages.

1. **Internal shooting.** In [Tuner/Shoot][shoot], tune assumes
   \(\lvert\theta_c\rvert<1\), and the resulting Gated.finish gives
   \(U_n=\mathrm{rangeG}\,\theta_c\). Hence the literal theorem permits
   \(\theta_c=0\) and gives \(U_n=0\). Its comment explicitly says that
   these shooting coordinates remain to be connected to the physical
   scheme. The zero target must not be excluded merely because the
   surrounding construction is described as massive.
2. **Positive reference signals.** [Jasper/Source][jasper],
   Service, requires a strictly positive margin, positive signal
   readings above that margin, pairwise separation, and convergence
   of the actual blocked density readings at reference level zero.
   Its PathBand describes the selected common trajectory, not the
   original Wilson–Majorana cutoff family by identity.
3. **Physical divergence readings and fitted masses.**
   Physics.Signals.Read retains the positive margin and bounds the
   axial and vector readings against the positive reference signals.
   Plateau/Tow.Honors includes an exact divergence relation and a
   coefficient error bound. Affina/Pearls.backs supplies the actual
   unrescaled identities. Only then does destiny use the positive,
   distinct fitted masses to express the final identities with
   rescaled scalar and pseudoscalar densities. [Physics][physics],
   [Tow][tow], [Pearls][pearls]

The useful adaptation target is therefore the combination of internal
shooting and a proved physical mass/source matching statement. The
zero shooting coordinate is an actual permitted input to one theorem.
It is not already a zero of the original B08 mass numerator, nor has
its original B08 determinant been identified.

Putting the positive reference margin equal to zero violates
Service.margin and Signals.Read.room. A family of positive margins
tending to zero is a different possible argument, but it needs the
corresponding common-source convergence and physical mass conclusion.
The existence of a separate positive massive construction for each
margin does not establish these additional limiting assertions.
This review neither rules out such an adaptation nor treats it as
proved.

There is also a separate conditional route in
`PCACReadout.fit_limit_of_relative_defects` and
`PCACReadout.fit_limit_of_accumulated_defects`: their reference-mass
argument may be identically zero. These fit-limit statements do not
themselves require the later positive and separated reference service.
They still require the stated actual denominator and defect hypotheses.
Thus a zero reference vector is admissible for that conditional algebra;
the missing step is to prove the corresponding original physical
readings and errors. [November mass comparison][mass-comparison]

The updated QCD audit also explains exactly why the final density
rescaling alone does not calibrate a flavor generator. The finite
contact proof allows an arbitrary Grassmann spectator, and the axial
identity retains its complete Wilson remainder. The outstanding
comparison is to carry the prescribed action on an insertion through
the same calibration, blocking, and limit. Omitting the Wilson
remainder or demanding that its unsubtracted expression vanish would
misstate the source's method. [Contact checks][contacts],
[updated supplement][qcd-audit]

## 3. Which hypotheses must be transported to the original B08 problem

The source theories and source operators differ. The reviewed massive
QCD construction has SU(3), six fundamental Dirac flavors, and their
determinants. The B08 construction has SU(2), one adjoint Majorana
field, the original signed Pfaffian, the original thermal spin
structure, and the complete spinor insertions \(S_0,T_0,\chi\).
The QCD bilinear current labels are not those odd supercurrent
insertions. [QCD review][qcd-readme], [original Ward source][ward]

| Proposed import | Required comparison for this use | What the inspected result does not provide |
|---|---|---|
| QCD mass shooting | Identify its internal mass reading with the original physical B08 mass or control their difference in the original normalization | The equation \(U_n=0\) alone is not \(P_N=0\) |
| QCD calibrated current estimates | Match the complete original source rows, their mixing, normalization, relevant contacts, and the trajectory used by the mass claim | Matching only a local bilinear or a separated divergence coefficient does not identify the original spinor source |
| Dirac normalization or covariance estimates | Prove their actual hypotheses for the adjoint Majorana operator, signed Pfaffian, and every saturated source coefficient used | A determinant identity or estimate cannot be substituted for the required Pfaffian coefficients |
| Finite QCD pressure bounds | Preserve the actual regulator and period assumptions, or prove their extension | The even-period theorem does not cover the odd multiples of three required by the declared B08 family |
| Bounds after blocking | Control the normalization factors and marked densities on the same effective trajectory and scale | Fine-volume pressure alone does not supply the coarse-volume or source bounds used after extracting scalar factors |
| Chiral auxiliary positivity | Establish the original observable dictionary, support/parity conditions, signed comparison, and applicable limit | Positivity for the auxiliary buffered class does not establish positivity for the original full spinor source algebra at finite cutoff |

The [QCD Finite/Strict theorem][strict] is especially relevant to
avoid an incorrect exclusion. Its lower bound allows unequal and
negative bare masses and does not require fixed-background positivity
of every determinant. Its hypotheses include an even period of at
least four. Its strict conclusion excludes the zero onsite value
\(m_i=-4\). The source uses full Grassmann saturation and explicitly
warns that the resulting fine-volume bound need not supply the
pressure control required after blocking. A source-active zero mode
therefore does not, by itself, refute that pressure theorem.

Similarly, the chiral [Smokestack][smokestack] positivity hypothesis
is explicitly AtSupport false on the buffered band. This parity was
checked in the primary definitions: [Mark][mark] requires Fine with
the same Boolean argument; [Dance][dance] assigns false to the unit,
true to each generator, and the exclusive-or of the two parities to
a product. Thus false is the even class. Reflection preserves that
class. The fact that a product of two odd sources is even does not
make either unreflected odd test eligible for this even-test
positivity premise. [Roll.rate][roll]
compares the actual and auxiliary readings eventually in the cutoff
under the required admissibility condition; Roll.both passes to
common selected limits. The [review trace][chiral-trace] identifies
this as even-observable auxiliary positivity followed first by the
ultraviolet limit and then by the volume limit. This route is not a
proof of exact full-field finite-cutoff positivity. Its narrower
scope is also not an inconsistency of the stated limiting theorem.

No theorem in this review changes the representation, fermion
measure, source algebra, or regulator of a credited B08 claim.
An alternative adjoint Ginsparg–Wilson Majorana construction remains
a separate route unless the actual hypotheses and required comparison
are proved, as the new priority directive itself requires.

## 4. What the completed Wilson work contributes to this comparison

The [normalization result][normalization] supplies an original
Majorana signed partition floor through \(m=-1\), a small explicit
extension below that boundary for every required cutoff, and the
all-real-mass comparison for even temporal periods. It addresses a
normalization hypothesis that any imported fermionic induction must
retain. It is not a bound on the B08 response determinant. Its
negative heavy-mass numerator remains positive and cannot supply
B08.3.3.

The [source-active kernel result][kernel] gives actual original
negative-cap zero modes with nonzero complete magnetic source and
exact four-source saturation. Its source inverse is not essentially
bounded at those fixed negative masses. An imported argument needing
a uniform inverse bound must therefore justify a different valid
hypothesis on the actual domain, or retain the source Pfaffian
polynomials directly. The same calculation proves that the
two-gluino cofactors vanish on the four-dimensional singular stratum.
It does not prove divergence of a signed integrated source observable.

The [complete Haar contact calculation][haar] identifies the action
derivative and both differentiated source rows before an estimate.
The source-active example makes its four-gluino action contact
nonzero, while the centered-time readouts cancel that exceptional
response. Thus it is neither a physical negative numerator example
nor a disproof of integrated cancellation. It gives an exact
original-source contact that the contemplated November matching
must account for whenever that matching differentiates these
insertions.

These results constrain the actual transfer problem. They are
retained as bounded evidence, without inferring a massless limit
or repeating a previous completion award.

## 5. The acceptance test remains the original one

For the declared common family, the cutoff, time, and coupling are

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
g_N^2=1/\log N,\qquad\beta_N=4\log N.
\]

A completed direct residual construction must give original-cap,
regular masses with the original physical residual tending to zero:

\[
|m_N|\le\frac1{2592},\qquad
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\]

The finite prefix needs the regular choices required by the
construction; arbitrarily small physical residuals are an eventual
condition. Every displayed amplitude and every product retains the
original signed integrations. In particular the numerator and
determinant are products of separately integrated amplitudes, with
their two independent gauge histories. [Earlier scope audit][earlier]

A uniform positive lower bound on \(\widehat\delta_N\), exact roots,
electric dominance, a fixed rate, or a computable cutoff threshold
is not independently added to this acceptance test. Such conditions
must be proved only if a particular proposed argument uses them.
Likewise a proof of the original lattice residual does not require
an unrelated identification of a conventional QCD mass scheme or
every continuum flavor Ward identity. Current/contact matching is
necessary when it is invoked to identify the imported quantities
with the claimed original ones.

The other literal route remains an actual negative numerator on
the lower side of a verified common auxiliary interval, paired with
the already accepted positive endpoint, followed by the admissible
critical or residual witness in the original cap. The auxiliary
interval may have a theorem-backed extension; it cannot replace
the critical cap. Nothing in the November directive modifies these
clauses.

The inspected November statements and the completed bounded
Wilson results supply no such negative side or original mass
sequence at present. The exact accounting remains

\[
\frac{1012}{25}+0=\frac{1012}{25}=40.48,
\qquad
40.60-\frac{1012}{25}=\frac3{25}.
\]

B08.3.3 and B08.3.5 remain open; the accepted B08.3.4 award is
unchanged. Other atoms and all weights/criteria are unchanged.

## Review independence

The reviewer identified the literal zero-target permission in
Tuner/Shoot, distinguished it from the positive reference and
physical mass stages, and requested precise source/contact and
normalization limitations. These are acceptance counterchecks of
the inspected declarations. The reviewer did not author the
prospective physical transfer theorem, the component scientific
notes, or their verification programs. Their authorship and
distinct mathematical/implementation reviews are recorded
separately. This internal AI review does not constitute external
human refereeing or formal verification.

[priority]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c926bd73b20bfa10a629bcedb10db691760f4741/NOVEMBER-CONSTRUCTION-PRIORITY.md
[earlier]: ../../reviews/auxiliary_interval_and_direct_residual_scope_audit.md
[qcd-readme]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/README.md
[qcd-audit]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/mass-current-normalization.md
[contacts]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/checks/MassCurrentProof.lean
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
[physics]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Physics.lean
[pearls]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Affina/Pearls.lean
[tow]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Plateau/Tow.lean
[shoot]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Tuner/Shoot.lean
[jasper]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Jasper/Source.lean
[strict]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Strict.lean
[smokestack]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean
[mark]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Buffered/Mark.lean
[dance]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reed/Dance.lean
[roll]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean
[chiral-trace]: https://github.com/yang-mills-group/chiral/blob/d90e1031fbd7cd06372bf359678e60bb92065533/docs/su5-reflection-positivity-trace.txt
[chiral-assessment]: https://github.com/yang-mills-group/chiral/blob/d90e1031fbd7cd06372bf359678e60bb92065533/docs/assessment-1.tex
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/921a1441fc3c99e454e96e083ce8881ceb7313ac/n1/research/cliff40_20261126/15/b08_bv_exact_center_20261129/haar/inputs/current_and_ward.md
[normalization]: ../../negative/complete_mass_boundary_normalization_and_tail_sign.md
[kernel]: ../../source/complete_source_active_negative_kernel.md
[haar]: ../../residual/complete_signed_haar_contacts_and_inside_clover.md
[mass-comparison]: ../mass/fixed_reference_mass_calibration_transfer_audit.md
