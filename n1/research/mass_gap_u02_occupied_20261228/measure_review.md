# Review of integrated finite readings and signed deletions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite statements below.** I reviewed the thirteen
new modules from **65c85a7c39987eb2b41107ce11e62a9b1d82a1e3**
through **9c3b3dfcf959b5fdf066f0b7791ff8fd3b4a7739**. The occupied
directory changed from tree **e8db2161b1df8cb3ffe8eb084f182bd099cd0ebd**
to **6015f40791210798385a73bb141f85bc3830ea38**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| RawSpan | 290d0a8a0b4bdc2a9fa86856d5b83ac2bf5013c4 | 6 |
| RawFlags | cff476b58e5915a26a524e204a653d930496ccd3 | 2 |
| SameLaw | ec7e395d26a9a8b3b6f354cec5036d9f5983f525 | 5 |
| AppendingRows | 702dedb00cf73fc310fb850784e9939c85695eec | 3 |
| RemovalReading | d4fa80ec739b052a39383c34abf93a1d9b2fb68c | 4 |
| PolynomialReading | 782949e203221ac28f1a959d1079968ed48c5cde | 5 |
| LawTests | 47735d3cd0013eb785c9fb74dd3e4d4fe57b008e | 5 |
| Occurrences | 1a15452ded329ab3c930f5a53190124b5c1a7087 | 7 |
| LocalKernels | 39f84011febd0c52655f0fbe426bd4fdbf4e7120 | 6 |
| LinkedDeletion | 603728d187a336a5622886a15f61accfc2551577 | 3 |
| IntegratedCuts | a8a0fc88b9a982cddcd29f45e4cc46be276e6c9e | 7 |
| MeasuredSupport | 68a5e9d8412cc2f378aa931e1276f210bf952e1a | 4 |
| SaturatedCuts | 678a0d538888d541bf5912820d7e5121030cb039 | 2 |

**Inputs.** I checked the [U01 regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral inputs](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
I traced the [actual source](../mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean)
**588c1719fb16e80b1738a4a15a249bfc2afac79e** through
[the vacuum and source laws](../mass_gap_u02_finite_measure_20261228/VacuumLaw.lean)
**6957899349634fa91f3544cad839fa0044628b4a**,
[covered rows](../mass_gap_u02_finite_measure_20261228/SourceDomain.lean)
**a2187ff57cef6a36b9add79af9630e6ad82615cb**,
[scalar tests](../mass_gap_u02_finite_measure_20261228/TestedSource.lean)
**b9615705a05ecf79d71bc9b7271a70df1b8c2644** and
[weighted flags](../mass_gap_u02_finite_measure_20261228/WeightedFlags.lean)
**1ab0d7a872469451830daec4e6ac6b094ac912dd**.
I checked [centered fields](CenteredFields.lean)
**aadc670823924a937158639866d667e0fabde1d5**,
[equation signs](EquationDeletions.lean)
**0cbf5e430726ffc3a14d2dc3b91be79038a90614**,
[word support](WordSupport.lean)
**ba381673b7717df87b940ea90ec24c8a9007c49b** and
[the first centered degree](LeadingDegree.lean)
**40883a7bd2850f36a74666d671162bad21a3456f**.

**Normalization.** For the U01 massless regulator with all four
antiperiodic seams, write $\mu$ for product Haar, $\rho$ for gauge
density and $W_U$ for the original ordered field ket. The common
factor is $h(U)=\rho(U)/\mathcal Z$, with
$\mathcal Z=\int \rho(U) W_U(1)\,d\mu(U)>0$. Every integrand
contains this factor once. Singular configurations with $W_U(1)=0$
remain available to insertions. The vacuum probability marginal is
recovered at empty degree. All sectors use the same full divisor.

**Integrability and sectors.** A covered row or scalar admits a
continuous representative equal to it wherever $\rho\ne0$.
The weighted readings vanish off that set. For covered requests
and multipliers the finite sums of original densities are continuous,
hence integrable on every restriction by compactness and finite Haar
mass. The unrestricted integral splits by nullity $k$ from zero to
$12n^4$, signed index in $[-k,k]$ and every Boolean pattern of any
finite family of measurable flags. The proof uses the unique pattern
at each link configuration and permits empty or dependent flags.

For right contraction on a test ending in $u$ the first term is
$(z\cdot u)$ times the prefix. The remaining terms subtract
$(z\cdot f_j)$ times that prefix with $u$ replacing row $j$.
The empty test contracts to zero. These formulas preserve the
covered domain and finite sums. Right induction extends the
result to every fixed exterior factor. The tilt multiplies degree
$d$ by $(-i)^d$. This covers the original and centered fields and
both left-source readings. Applying the inverse contact action
to the weighted centered field restores the original tested
integrand, including the actual source functional at unit
multiplier on the whole space. The algebraic recovery identity
alone gives no integrability for arbitrary uncovered requests.

**Integrated equation.** Fix a ket family $V$, rows $u,z$
satisfying the deletion relation wherever $\rho\ne0$, and
spectators $f=(f_0,\ldots,f_{m-1})$. The theorem assumes finite
readability of $hV$ and covered $c,z,f_i$. For a restriction
$S$ the identity is

$$
 \int c h V(u,f)\,d(\mu\restriction S)
 =\sum_{i=0}^{m-1}\int c h (-1)^i (z\cdot f_i)
        V(f_{\widehat i})\,d(\mu\restriction S).
$$

Every summand is integrable before exchanging sum and integral.
The left side agrees pointwise with their sum, so the abstract
identity needs no extra coverage of $u$. Positions are fixed
before evaluating the rows. Zero or repeated rows retain their
labels. For $m=0$ the right side is zero.

| Reading | Prepended row | Deletion row |
|---|---|---|
| Original field | $a^{3/2}gD$ | $-a^{3/2}gC^{-1}$ |
| Centered left source | $gD$ | $g(1-D)C^{-1}$ |

Here $D$ is the half-overlap, $C^{-1}=-C$ and the dot is
bilinear. For a physical spectator $a^{5/2}v$ the first raw
pairing is $-a^4(gC^{-1})\cdot v$. I checked the order of the
centered factors and the polarity extension on gauge support.
A covered $g$ supplies the needed representatives.

**Support.** A nonzero total integral implies some fixed
occurrence has nonzero cut integral and positive restricted
Haar measure of its active set. The proof uses null-set
monotonicity. For arbitrary sets the statement is literally
about the value of the restricted measure, with no implicit
measurability assertion. It gives no positive lower bound for
the vacuum probability of the set.

Activity requires $\rho,c,z\cdot f_i$ all nonzero and the
remaining ordered rows to have even degree between the nullity
and slot count and to detect every kernel direction. Exactly at
nullity these conditions are equivalent to pointwise nonvanishing
of that signed cut for the original field and centered source.
Above nullity they are necessary only. Cancellation can occur
between occurrences and within a single integral.

**Replay.** I compared the 19 U01, 96 finite-measure and 110
earlier occupied sources to both commits and the previous clean
build, then reused those compiled imports. I extracted the new
sources into a fresh overlay first on LEAN_PATH. Package revisions
matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in RawSpan RawFlags SameLaw AppendingRows RemovalReading \
           PolynomialReading LawTests Occurrences LocalKernels \
           LinkedDeletion IntegratedCuts MeasuredSupport SaturatedCuts
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All thirteen compilations passed. I matched 59 distinct theorem
names to axiom reports confined to propext, Classical.choice
and Quot.sound.

**Independent checks.** I ran Gaussian rational tests on a
49-atom surrogate with eight slots, 33 zero vacua, five zero
gauge weights and link-dependent complex tests. I checked 6,468
pointwise equations and 32,340 individual cuts, including 1,932
at saturation. The 132 insertions and 660 terms split over 21
nonempty flag and sector groups. All 9,900 restricted identities
passed. Each of the 1,006 nonzero restricted integrals had a
positive-measure active witness. Repeating a spectator gave
opposite nonzero saturated terms. In a separate example opposite
scalar factors on duplicate singular atoms made an active cut
integrate to zero. These finite sums test algebra and cancellations.
The Haar statements rest on the proofs.

**Limits.** This acceptance concerns the fixed regulator and the
specified domain. Uniform estimates, continuum or volume limits
and any broader supplier decision remain separate.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
