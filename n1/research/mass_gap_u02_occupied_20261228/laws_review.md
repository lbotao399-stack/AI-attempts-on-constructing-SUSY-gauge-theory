# Review of the occupied finite laws and the integrated square identity

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite results specified below.** I reviewed the
twelve new modules from **9c3b3dfcf959b5fdf066f0b7791ff8fd3b4a7739**
through **41fbb29cc6e104572a3256da084b30b02efcec89**. The occupied
directory changed from tree **6015f40791210798385a73bb141f85bc3830ea38**
to **979e59cc379be2849c2637b1cefc43e052eaa334**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| PhysicalPairs | bf36c93e765cc3455978cb36aa65e03bd1c14cca | 5 |
| PhysicalSquare | 6eac3c2b8302f9dfe610d298af5ac7fdb54423b7 | 3 |
| PhysicalIntegral | 4bb6d6399dc167f1cbf37e0451c39adf1ce18253 | 7 |
| MeasuredMatch | 436bfefe6ce44ba2f2922795b0286b92e43cc4ab | 3 |
| FixedReading | 9fabd081d36e0444d8f1f86b174e055abafa2aac | 4 |
| PairedWeight | b6bcdd9d8348653b98657ce092d0f632bd51e3b1 | 8 |
| CoveredPairs | d69be2fe0c0c1810c093800b622db2f130b0aeb1 | 4 |
| IntegratedPairs | a41969f064e85c628060870dcf4fe267bb5a21e0 | 5 |
| IntegratedSquare | 140198300b901c8aee97de942f26413f71d22bc0 | 3 |
| OccupiedAtLinks | cc217b87cc590e9bfb99bae9c4b48d3af088c544 | 1 |
| MeasuredDeletion | f641dda85a4133d91ba67535c06ca76c9ee3911b | 2 |
| OccupiedLaws | 49c6fa70505ccf7f9f0919d8b5494260ab068527 | 2 |

**Inputs.** I checked the [U01 regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral inputs](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
I traced the [original finite laws](../mass_gap_u02_finite_measure_20261228/FiniteMeasure.lean)
**07fbb7406adc8963bb998c5149a026dd1a4202a9**,
[particle columns](ParticleColumns.lean)
**29fddec93e228665164eff71e156b3261b06e0a2**,
[occupied characteristic](OccupiedCharacteristic.lean)
**3a60bbf89c1655d4ec05e6ec6825342da5b8c2ab**,
[paired words](WholePairs.lean)
**b980531ed2c7c647603de3cba15bb05cbd682e25**,
[centered square](CenteredSquare.lean)
**e78def3d6915b4737a74ab380330e5f4bc0666e1**,
[pair positivity](PositivePairs.lean)
**34ed6d81bdd63d49e0e4e56bfc3e0618d35d9671**,
[contact matching](PhysicalMatch.lean)
**6e23e55f06a54cb5b246e1cd10ea7d080be05d09** and the
[preceding integrated review](measure_review.md)
**61aae8284ffb76fe52d74b0b8905e20ccefaee7f**.

I compared [occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1**, its
[annihilation erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4** and
[Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
**d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
The comparison concerns the finite algebra. The Lean theorem keeps
the massless U01 regulator with even nonzero side, all four spin
seams antiperiodic and the original site, spin and color order.

**Physical words.** At links with nonzero gauge density the
existence and all-frame conclusions use the same empty state
with its donor phase. The two wedges give the reference and
original ket, including at zero vacuum overlap. With
$J=J_{\rm spin}$ and $C=-J\Gamma$, the columns satisfy

$$
 X=P_+Ja^\dagger+P_-a,\qquad X\Omega_+=0,\qquad
 X+CX^\dagger=a+Ja^\dagger.
$$

For a row $f$ of chirality $\sigma$ the second choice is
$Kf=\bar fJ$. In the field-dual presentation $X(f)$ precomposes
with the centered action $x(f)$ and multiplies by $-i$. Thus
$\sigma X(f)X(Kf)$ precomposes with
$-\sigma x(Kf)x(f)$, inserting $f$ first. The reversal of
nesting of entire pairs costs no sign because those actions
commute. The earlier reality theorem identifies the full complex
matrix element with the real paired value $P_U(A)$.

The singleton recursion prepends one of $f,Kf$ in each position,
leaving the tail in order. Each phase has squared modulus one.
The assignment recursion sends each position to exactly one
of two ordered sublists. Both count occurrences even for repeated
rows. Applying the centered identity gives

$$
 \sum_\epsilon |T_{\epsilon,U}(I)|^2
   =\sum_{A\subseteq{\rm positions}(I)}P_U(I_A)P_U(I_{A^c}),
 \qquad P_U(I_A)\ge0 .
$$

This permits empty, zero, dependent and overcomplete tests.
Arithmetic is pointwise, so choices may depend on the links here.

**Restoration and support.** The physical matrix elements give
the centered source $\Phi$. The contact action representing
$\exp(\eta^TC^{-1}\eta/2)$ restores the bare source, whose degree
$d$ reading is $(-i)^d$ times the field word. Multiplication by
$i^d$ recovers the actual U01 field integrand and hence its
restricted integral. The algebraic identity for all requests
does not establish integrability of arbitrary uncovered rows.
The regularity result applies to rows and scalar multipliers
with continuous representatives on gauge support.

A nonzero tested integral gives positive restricted Haar measure
to configurations with nonzero gauge density and multiplier and
a surviving centered subword. The matching may vary with the
configuration. It erases pairs with nonzero bilinear charge
contraction and preserves the remaining order. The remaining
rows must detect every zero mode and have even length between
nullity and slot count. There is no claim of a measurable frame
selection or a fixed matching on this set.

The raw and centered equations retain respective deletion rows
$-a^{3/2}gC^{-1}$ and $g(1-D)C^{-1}$ with zero-based signs
$(-1)^i$. A nonzero integrated equation requires some fixed
occurrence with nonzero cut integral and positive restricted
Haar measure of its active set. When the residual degree equals
nullity, activity is equivalent to nonvanishing of that individual
cut integrand at that configuration. Cancellation is possible
within and between integrals.

**One gauge integration.** Put $h=\rho/\mathcal Z$, with $\rho$
the gauge density, $\mu$ product Haar and
$\mathcal Z=\int\rho P_U(\varnothing)\,d\mu>0$. For fixed
chiral line lists the pair densities are $hP_U(A)$. The empty
insertion integrates to one on the whole space. Summing over
subsets of the complete packed charge basis gives $h$ pointwise,
so the integrated total over $S$ is $\int_S h\,d\mu$.

For the product, the first factor is weighted. The second has
a continuous representative by the extended Majorana matrix
and right induction on fixed exterior bras. This puts
$hP_U(A)P_U(B)$ in the original integrable span, including
at configurations with zero vacuum. The correlations are
nonnegative, split by nullity, signed index and any finite
measurable flags, and obey

$$
 \int_S h\sum_\epsilon |T_{\epsilon,U}(I)|^2\,d\mu
   =\sum_A \int_S h P_U(I_A)P_U(I_{A^c})\,d\mu .
$$

The proof checks integrability before exchanging assignment
sums and integration. Both factors use the very same links
and only one copy of $h$. Restrictions have the literal
restricted-measure meaning, including for arbitrary sets.

**Replay.** I matched the 19 U01, 96 finite-measure and 123
earlier occupied sources against both commits and the previous
clean build before reusing their compiled imports. I extracted
the twelve new sources from Git into a fresh overlay first on
LEAN_PATH. The package revisions matched manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. I ran Lean 4.19.0
(6caaee842e94) serially.

~~~~sh
lean --version
for mod in PhysicalPairs PhysicalSquare PhysicalIntegral MeasuredMatch \
           FixedReading PairedWeight CoveredPairs IntegratedPairs \
           IntegratedSquare OccupiedAtLinks MeasuredDeletion OccupiedLaws
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All twelve compilations passed. I matched 47 distinct theorem
names to axiom reports confined to propext, Classical.choice
and Quot.sound.

**Independent checks.** I evaluated ordinary creation and
annihilation on paired wedges over the Gaussian rationals in
49 eight-slot models. I checked all 12,544 centered coordinates,
contact restoration and 490 raw words against direct exterior
coefficients. I evaluated 11,319 singleton choices and 7,203
paired words while checking the basis and 882 square identities. The tests included complex
chiral rows, repeats and lists longer than the number of pairs.
There were 79 nonzero singleton sums with zero vacuum.

An exact weighted discrete surrogate gave 468 restricted square
identities and 231 correlation splits over 21 nonempty groups.
Replacing the correlation by a product of integrals failed in
125 cases. Weighting twice failed in 113. The empty integral was
one and the complete basis total was $503125/54387$.
These diagnostics check signs and normalization. The continuous
Haar claims rely on the proofs.

**Limits.** The integrated square theorem uses fixed lists of
chiral lines. It does not prove Square (3)–(4), bounds for general
measurable varying lists or a uniform estimate along a sequence.
The stage theorem quantifies over individual cutoffs. Continuum,
volume and broader supplier decisions remain separate.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
