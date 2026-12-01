# Distinct mathematical review of the November transfer calculations

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/acceptance_new.
Original research input: 921a1441fc3c99e454e96e083ce8881ceb7313ac.
Priority input: c926bd73b20bfa10a629bcedb10db691760f4741.
Canonical assessment: 6628e24b45b30b59b79c3093d7aa6bb2efc15138,
map 1.5.0, reviewed Wilson score 1012/25.

## Decision and scope

**Accept the three November components as bounded mathematical results
and source comparisons, with zero completion credit.** The six-flavor
fit calculations, the complete original Majorana axial contact identity,
and the precise QCD/chiral hypothesis tests are correct within their
stated scopes. None establishes the original negative numerator or the
required admissible physical mass sequence.

The reviewed components are the [mass comparison][mass], the
[complete current/contact transfer][current], and the [original
Majorana and chiral test-domain comparison][transfer]. The separate
[acceptance audit][scope] records the unchanged literal criteria. It
is a reviewer countercheck, not an independently authored existence
theorem that receives a self-review here.

The original sources were read, and the reviewer independently
matched the full cached bytes and remote Git blobs of the 30 distinct
external source files in the union of the three component registries.
The external QCD source is pinned at
53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, its review at
9b2971888b9d525431bdb398ae2cb3ac33bf28e5, the chiral source at
986dd35e0c0c930b90b0cd5886fb066ff7126be0, and its review at
d90e1031fbd7cd06372bf359678e60bb92065533. This review does not
rebuild those Lean projects or certify every external dependency.

## 1. Complete six-flavor calibration

The mass note uses all 30 oriented off-diagonal readings. In the
matrix notation already defined there, the quadratic coefficient
matrix, its inverse, and its determinant are

\[
8I+2J,\qquad \frac18I-\frac1{80}J,\qquad 655360.
\]

The difference from the minimizing quadratic loss is exactly

\[
8\sum_i p_i^2+2\left(\sum_i p_i\right)^2.
\]

It is strictly positive for every nonzero real perturbation. Thus
the fit is unique, and the displayed inverse is not an assumption
about solvability.

After combining the two orientations of each pair, the coefficient
absolute sums reproduce all four claimed error constants:

\[
\begin{aligned}
5\cdot\frac15+10\cdot\frac1{20}&=\frac32,\\
\frac25+8\cdot\frac3{20}+6\cdot\frac1{10}&=\frac{11}{5},\\
\frac35+8\cdot\frac3{20}+6\cdot\frac1{10}&=\frac{12}{5},\\
8\cdot\frac14&=2.
\end{aligned}
\]

These are respectively the single fitted mass, fitted pair sum,
pair-fit residual, and fitted pair difference bounds. The exact
checker retains both orientations rather than treating the 15
unoriented pairs as a different model.

With the reference margin and reading error specified in the mass
note, the inequalities are

\[
\begin{aligned}
\tau-\frac32\frac{\tau}{100}&=\frac{197}{200}\tau,\\
3\tau-\frac{11}{5}\frac{\tau}{100}&=\frac{1489}{500}\tau,\\
\tau-2\frac{\tau}{100}&=\frac{49}{50}\tau.
\end{aligned}
\]

The pair-sum starting value is \(3\tau\): two positive reference
values, each at least \(\tau\) and separated by at least \(\tau\),
have sum at least \(3\tau\). The resulting density-factor estimates
are exactly

\[
\frac{(12/5)(\tau/100)}{(1489/500)\tau}
 =\frac{12}{1489},\qquad
\frac{3\tau/100}{49\tau/50}=\frac3{98}.
\]

These divisions use the positive reference service. They cannot be
performed by setting that service's strictly positive margin to
zero.

That restriction must not be transported to different conditional
theorems. Tuner/Shoot.tune permits its internal target to be zero.
The two PCACReadout fit-limit theorems likewise permit an identically
zero reference-mass vector. They retain their own actual denominator
and relative-defect premises. The revised mass note distinguishes
these facts from the later positive and separated physical reference
service. No additional positivity requirement is imposed on an
otherwise valid original B08 residual proof.

The mass note also keeps the entire axial transport term
\(-2\,\mathrm{chord}(\cdots,\mathrm{passenger}(M_i))\).
In the source's pricedB estimate, the first contribution is bounded
by one half of the physical reading allowance; the passenger
contribution is bounded by the other half through the displayed
inequality \(\mathrm{Cr}\le r\tau_V/2\). The final allowance is
\(r\tau_V\).
Internal zero shooting alone sets neither of those contributions
to zero.

The original QCD finite partition theorem permits negative and
unequal bare masses under its stated even-period hypotheses. Its
strict result excludes the zero onsite value. The source's warning
about transporting a fine-volume lower bound through blocking is
retained. None of these statements is a lower bound on the original
B08 response determinant.

## 2. Complete Majorana contact transfer

The current note transfers the finite trace-zero mechanism itself
to the complete original signed Majorana polynomial. It does not
replace that polynomial by a Dirac determinant.

The original gamma and charge conventions give

\[
\gamma_5^TC=C\gamma_5,\qquad
\{\gamma_5,K\}=0,\qquad [\gamma_5,W]=0.
\]

Here \(K\) and \(W\) are the original kinetic and Wilson terms already
defined in the Ward source and used in the component note. Applying
the even variation \(\delta\lambda=\gamma_5\lambda\) to the full
Majorana quadratic form gives

\[
\begin{aligned}
\delta\left(\frac12\lambda^TCD_W\lambda\right)
&=\frac12\lambda^TC\{\gamma_5,D_W\}\lambda\\
&=\lambda^TC\gamma_5(m+W)\lambda.
\end{aligned}
\]

The factor \(1/2\) cancels against the anticommutator's factor two.
The mass coefficient is therefore \(m\) in this bilinear convention.
Copying a two-flavor Dirac mass-sum coefficient would be incorrect.

For a linear even Grassmann variation, the top-degree coefficient
changes by the trace of its matrix. The complete trace here is
\(3N^4\operatorname{tr}_{\rm spin}\gamma_5=0\).
Applying this identity to the entire finite polynomial
\(e^{-S_f}O\) gives

\[
\int d_C\lambda\,e^{-S_f}
 \lambda^TC\gamma_5(m+W)\lambda\,O
=\int d_C\lambda\,e^{-S_f}\delta O.
\]

The sign follows from differentiating \(e^{-S_f}\); the variation
is even, so its product rule introduces no extra sign between the
two source contacts. The identity holds for arbitrary ordered
spectators, including overlapping insertions. It is polynomial
at singular backgrounds and may be Haar-integrated without any
pointwise inverse or division by the Pfaffian.

The local version is also correct. The antisymmetry of the full
matrix \(CD_W\) combines the two variations of its quadratic form:

\[
\delta_xS_f=\lambda_x^TC\gamma_5(D_W\lambda)_x.
\]

This keeps all cross-site hops. At this stage the full
\((D_W\lambda)_x\) cannot be replaced by
\(((m+W)\lambda)_x\). Only summing the complete identity over sites
eliminates the kinetic bilinear. The two local source contacts carry
the separate indicators of the two insertion sites, exactly as in
the note's equation (5b).

All three original source families are retained. Their Clifford
factors give

\[
\delta\chi=\gamma_5\chi,\qquad
\delta S_0=-\gamma_5S_0,\qquad
\delta T_0=-\gamma_5T_0.
\]

Consequently the complete \(\chi/\chi\) matrix has the two contacts
\(\gamma_5\widehat{\mathcal G}^{\chi}
+\widehat{\mathcal G}^{\chi}\gamma_5^T\).
The complete centered \(S_0/\chi\) and \(T_0/\chi\) matrices instead
have
\(-\gamma_5\widehat{\mathcal G}
+\widehat{\mathcal G}\gamma_5^T\).
Spatial sums and centered time differences commute with this
variation. All four spinor outputs remain in each expression.

At zero bare mass, the full Wilson insertion remains on the left.
Its disappearance is not inferred from the trace-zero measure
variation. No continuum anomaly conclusion is asserted from this
finite identity. For products of separately integrated amplitudes,
the variation acts on each original history separately; the
four-gluino contact in one history is multiplied by the independent
two-gluino coefficient in the other.

The source-identification obstruction is correctly limited. Each
specified QCD meson is even under fermion parity. The actual section,
mixing, and continuum field maps preserve that parity. An
intertwining linear map cannot identify such an individual label
with a nonzero original odd current: the parity-transformed image
would equal both \(\chi\) and \(-\chi\), hence \(2\chi=0\).
The original coefficient field has characteristic zero, and the
complete clover source is nonzero.

This does not exclude even products of odd sources, and it does
not describe the entire QCD hierarchy as even. The source explicitly
contains odd baryons. It also does not identify the fixed-link axial
variation with the original supersymmetry variation, which changes
the links and retains the original gauge-force and cubic contacts.

## 3. Exact original-model test of the imported inverse hypothesis

The root transfer note reproduces the QCD real-part lower-bound
argument by Cauchy–Schwarz and tests its exact hypotheses on original
Wilson backgrounds. The existence of a real negative eigenvalue
\(2m/3\) gives

\[
\inf_{\|\lambda\|=1}\operatorname{Re}
 \langle\lambda,D_W(m)\lambda\rangle
\le\frac{2m}{3}<0
\quad\left(-\frac1{2592}\le m<0\right).
\]

The premise with floor zero therefore fails, and the four exhibited
kernel vectors independently exclude a positive floor. At the lower
cap the negative eigenvalue is exactly \(-1/3888\). These are vectors
of the original full matrix, not an alternative operator substituted
for the physical theory.

The source-active norm ratio in the companion proof is pointwise.
For the original spatial sum and full lattice-field norm, its ratio
has exactly the factor \(N^2=N^6/N^4\), as displayed in equation
(5a) of the root note. This distinction was requested during review
and is explicit in the final version.

The extension to every odd admitted cutoff is sound. At free links,
the squared singular value is

\[
\left(m+\sum_\mu(1-\cos p_\mu)\right)^2
 +\sum_\mu\sin^2p_\mu.
\]

For odd \(N\), vanishing of all spatial sines forces the spatial
momenta to zero modulo \(2\pi\). The antiperiodic temporal momentum
can have zero sine only at \(\pi\) modulo \(2\pi\). The remaining
scalar is \(m+2\), which never vanishes in the original cap.
Thus the determinant, as a real-analytic function on the connected
full link configuration space, is not identically zero.

The curve argument in the note proves density of the invertible
backgrounds without discarding any links: a hypothetical open set
of zeros would give an interval of zeros along an analytic
simultaneous exponential path to free links, contradicting the
nonzero free determinant.

Hold one of the complete source-active kernel fields fixed. On
nearby invertible backgrounds, the operator norm satisfies

\[
\|\chi_t(U)D_W(U,m)^{-1}\|
\ge
\frac{\|\chi_t(U)\lambda\|}{\|D_W(U,m)\lambda\|}.
\]

The numerator tends to a nonzero number and the denominator to
zero. Continuity on the open invertible set gives a nonempty open
set above every finite threshold. Such sets have positive Haar
measure. The claimed infinite Haar essential supremum follows for
every odd admitted cutoff and each fixed negative mass in the cap.

The argument requires neither invertibility of every complementary
character nor exact nullity four at those other cutoffs. The exact
nullity and four-source saturation conclusions remain restricted
to the separately established \(N=39\) result. No integrated
moment is claimed to diverge, and no signed physical numerator
is assigned a sign by this inverse obstruction.

## 4. Chiral parity and normalized comparison

The actual primary definitions resolve the parity convention:
Fine assigns false to the unit and true to a single fermion
generator, combines products by exclusive-or, and preserves parity
under addition of like terms and scalar multiplication. Mark's
AtSupport uses that same value. The inspected positivity chain
requires AtSupport false on the unreflected test, so its test is
even. The parity of a product of two odd sources does not make an
individual odd source an admissible even test.

The normalized-integral comparison also keeps its full hypotheses.
The donor denominator is positive; the denominator error is at
most half of it; and the two required relative error estimates
control the numerator perturbation and denominator perturbation
separately. The two terms in the root note are

\[
\frac{bK'}{Z}
 +\frac{2b\,e^{S}K'}{Z^2},
\]

with each required relative bound retained. The displayed conclusion
follows from those inequalities. Positivity of an auxiliary
denominator alone would not justify it.

The admitted refinement cone and order of limits remain explicit.
The form theorem assumes the indicated convergence, and the
comparison does not supply an arbitrary interchange of ultraviolet
and volume limits. Nor is the external path identified with the
original fixed logarithmic Wilson family.

These are exact applicability statements about the cited
declarations, not a disproof of the external QCD or chiral
construction.

## 5. Independent executable replay and its limits

The two November programs were independently read and replayed
in read-only mode against their final receipts. The mass program
has one primary exact group; the current program has one primary
exact group. The root transfer note has no additional executable
group.

The current program checks all 4,096 local exterior monomials and
49,152 generator/monomial Leibniz identities, all 66 antisymmetric
quadratic coefficients, all four spinor outputs and three colors,
all four oriented Wilson directions with unrestricted color
entries, all six curvature planes, and 48 output pairs across
the three original source families. Its compact nonzero-source
witness keeps all 24 clover leaves and has source rank four.

The local exterior-algebra check is not a replacement of the
physical lattice by twelve variables. Extension to arbitrary
remaining-site spectators, the full exponential, and the
cross-site local action identity is analytical and stated as such.
The checker preserves the original charge-matrix Pfaffian
normalization. It neither evaluates the interacting Haar integral
nor executes a continuum source-matching theorem.

The mass program reproduces the complete 30-channel quadratic
loss and the exact rational error bounds above. It supplies no
empirical or numerical evidence for an original B08 root.

## 6. Unchanged acceptance and independence

For the declared family, the original condition still requires

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
g_N^2=1/\log N,\quad |m_N|\le1/2592,
\]

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\]

The finite prefix requires regular choices; arbitrarily small
physical residuals are eventual. No exact root, uniform absolute
denominator floor, uniqueness, electric dominance, stronger rate,
or unrelated continuum flavor-matching requirement is added.
When imported statements are used, their claimed original source
and physical mass identification must actually be proved.

The present results provide neither the negative physical endpoint
nor that regular residual sequence. B08.3.3 and B08.3.5 stay open,
and B08.3.4 retains its previously reviewed credit:

\[
\frac{1012}{25}+0=\frac{1012}{25}=40.48.
\]

The mass author is /root/endpoint_structure; the current author is
/root/signed_estimate; the hypothesis/test-domain author is /root.
The reviewer read their proofs and programs, checked sources,
replayed the programs, requested the explicit zero-target and
conditional-zero-reference distinctions, clarified pointwise
versus full-field normalization, and checked the local contact and
all-odd-cutoff extensions. The authors supplied and finalized the
scientific arguments and code. The reviewer did not author a
prospective physical tuning theorem or its verification program.

This is distinct internal AI mathematical review, not external
human refereeing or formal verification. Implementation review
of the aggregate gate is assigned separately.

## Frozen component bytes

The table below is generated from the final files. The aggregate
acceptance receipt independently binds this review and those
same component bytes.

[mass]: ../mass/fixed_reference_mass_calibration_transfer_audit.md
[current]: ../current/current_calibration_and_original_majorana_transfer_audit.md
[transfer]: ../transfer/actual_majorana_hypotheses_and_chiral_test_domain.md
[scope]: november_transfer_acceptance_scope_audit.md

| Component path | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| november/mass/fixed_reference_mass_calibration_transfer_audit.md | 16920 | 5c3d9b0d3dc831b8ad0121f3e599bddace8166c9344dcf52401d8d9bcb3b40b5 | 6847c17fc46212c1b77b1f86f9764f5ee241aadc |
| november/mass/verify_fixed_reference_mass_calibration.py | 10350 | 02faea726c8c62bb72f880b87c09cc60187bfb67e357aceb5206b5d44baf2570 | 1e028ad186e936f731e54b53e017550f0823ec6d |
| november/mass/mass_calibration_receipt.json | 7235 | f2313a43b8c47bc58af13e231832a185ea1dcd807c4f5ff30b9d3c6f88310f93 | 3238c1d1e5319bcc4421090cf94ce2a350aedfef |
| november/mass/inputs/retrieved_pins.json | 5140 | 85122daf8f4d094ad720135c6f137f86f540077b3878927c4668014d1dc75cc7 | c3c658dbeed08a955d55fedf52a4893aaca9c92b |
| november/current/current_calibration_and_original_majorana_transfer_audit.md | 14967 | 7e30a6909a7863762680a5a1ff5b8ad754ccacef1b150d8d661de6a387284936 | a717a5606a12ba9163b310db332e25b9fa5fb75b |
| november/current/verify_complete_majorana_axial_contacts.py | 16294 | 546ebfab1cc63284498c088c9812dd2469e2ee9c1fc82b1cba0f4b71194271ba | f42a2c492960525af7728728bafb1b9ec62a1c54 |
| november/current/verification_receipt.json | 6002 | 2df5baea3771d02d47fbf0d02ee2f87477ca9e96722d68ac432c01997fd7b892 | 5356c7d94e7dfdbfe744995c3f26c30157781cf4 |
| november/current/source_registry.json | 3717 | a027ec69b55c3e5302ce732113ad9d84c21f13ccfffef020c2fc393384257a94 | 272a1227b3d347e47af8467f7a916dec765fa6de |
| november/transfer/actual_majorana_hypotheses_and_chiral_test_domain.md | 15188 | 28ee405890a7cfa733577000024614e21ad305494e0b98a1fab8fa7eb4ee4584 | 296821d5780afa1996417fcffc67c1b88ce008a4 |
| november/transfer/source_registry.json | 4429 | 40fe7a02090399e02c1c5cbab9237597715de0e327739198391e214c1bd005ab | 53ddf2d49f729b9a28f75394afbe485bfed6d8f2 |
