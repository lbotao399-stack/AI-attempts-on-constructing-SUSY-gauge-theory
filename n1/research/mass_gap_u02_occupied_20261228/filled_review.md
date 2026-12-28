# Review of the physical CAR columns, ordered words and filled subspaces

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite identities and projector constraints below.**
I reviewed the ten new Lean modules from
**6dde834efeb93eca795853c9c279314cf9fbdfd8** through
**9f23274e1a29b5eb64f16b38980fdd4e8e4d3997**. The occupied directory
changed from tree **2d54b51b03da23470ac51f0f57077cdbde1d7ba1** to
**c05973b62af9aed53c368667af4948b888ed5bc9**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| FockOperators | 172adc6a223de8b537111b45ba07b678196b2477 | 7 |
| SourceCAR | ef6cda73e7d22ceba75cb07a713645104d2eb4d6 | 6 |
| OccupiedProjector | 13ed59992e6fddabd05972bdc6744ca69b6ee8c6 | 8 |
| ChiralSplit | 53269cba9a462f7ea9fcf6237d4092295f68d94b | 14 |
| FockWords | 5ecc8fe8171e23bbb7947c94ae717b1981ec8c1a | 7 |
| ParticleColumns | 29fddec93e228665164eff71e156b3261b06e0a2 | 8 |
| ParticleAdjoint | 91f9b749f89c0a70676268b28e877ac9883b87e7 | 9 |
| CARBlocks | bf7a7b236e84e9d8ee650cd30890bc57d8bd0715 | 8 |
| WilsonSplit | e821cccbc85cfa9d60d1337120508f79bdf8fdbc | 5 |
| FilledLine | c7cdd8cf9a2e57d9a932f7ffa671b710df8686e0 | 4 |

**Inputs.** I checked the [regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral inputs](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
The specific spectral input is
[actual_polarity_is_spectral_sign](../mass_gap_u01_admitted_spectral_20261228/ActualU1PolaritySpectralU01.lean)
**c03e3663d3ee9b28466b496cbae4d18e014be029**.
I checked the [undivided equations](CenteredEquation.lean)
**4fa1b67656fc686a6f1c6c984f421085b2f0ea1b** and use of
[the coefficient chart and unit norms](norm_review.md)
**5c7f7090f2641632dcb16c671917ecaaec323125**.

For the signs I compared
[measure §§1–4](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13** and
[occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** with the
[dagger erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4**.
The physical application here uses U01's equal sides and four
antiperiodic spin seams. The $12n^4$ slots retain lexicographic site,
spin and adjoint color order.

**Operators and chart.** Write $R_f$ for right exterior append, $L_f$
for right contraction, $x_f=R_f+L_{fC}$ and $T^*$ here for the
linear dual action $V\mapsto V\circ T$. The two columns are
$X(f)=-i x_f^*$ and $Y(f)=iL_f^*$. The earlier chart intertwines
these with $R_f^*$ and $L_f^*$, respectively. In particular the
sign in the second formula agrees with the contraction through the
degree tilt. Both columns are linear in the test. With antilinear
left pairing, $X(f)^\dagger=Y(\bar f)$ and conversely. Their two
self anticommutators vanish and the mixed anticommutator on $f,g$
is the bilinear $g f^T$ times the identity. The corrected reference
relation is $X(f)\Omega=0$ and $\langle\Omega,Y(f)V\rangle=0$.

Put $N=P_-$, $K=P_+J$, $J=J_{\rm spin}$. The physical particle
columns are $a=NX-KY$ and $a^\dagger=NY-KX$. The real matrices
$N,K$ satisfy $NK=KN=0$, $K^T=-K$ and $K^2=-P_+$. Thus the
column change preserves individual adjunction as well as the
mixed CAR metric $NN^T+KK^T=1$. It inverts to
$X=Na+Ka^\dagger$, $Y=Na^\dagger+Ka$. Since $C=-J\Gamma$ and
$C^{-1}=-C$, equation (1) becomes

$$
 O=X+CY=a+Ja^\dagger,\qquad O(f)=-i R_f^* .
$$

**Word order.** The leftmost factor acts last on a ket and first
on its test argument. Thus evaluating the ordered product on the
empty blade appends the tests in their written order. The chart
coefficient for any blade is the reference pairing with the
corresponding $X$ product. The $O$ product instead gives the raw
coefficient times $(-i)^k$. Multiplication by $i^k$ recovers
the original orderedWord, exactly the formula in (3) for these
specific kets. This holds on even nonzero side for every degree
and complex test list, with no independence requirement on the
rows. The algebraic word identity needs no spectral assumption.

**Projectors and filling.** Write $W$ for the original massless
field functional and $\Pi=(1+\operatorname{polarity}(H))/2$.
For $\mathrm{gaugeDensity}(\beta,U)\ne0$ this is the positive
Wilson spectral projector. The signed spin swap means
$\bar\Pi=J\Pi J^T$. Hermiticity gives $\Pi^T J=J\Pi$.
With $D=(1+\Gamma\operatorname{polarity}(H))/2$ one has
$\Pi=N+\Gamma D$ and $D=P_+\Pi+N(1-\Pi)$. On the last slot
$W L_f=W R_{fCD}$ and $W x_f=W R_{f(1-D)}$. I obtain

$$
 N(1-D)+KCD=\Pi,\qquad NCD+K(1-D)=J(1-\Pi),
$$

$$
 a(f)W=O(f\Pi)W,\qquad
 a^\dagger(f)W=-O(fJ(1-\Pi))W .
$$

Consequently $a(f(1-\Pi))W=0$ and
$a^\dagger(f\Pi^T)W=0$. The transpose places the created
column $\Pi f^T$ in the filled range. The analogous reference
constraints use $P_+$ and follow from $X(f)\Omega=0$.
Together with the earlier unit norms, on even nonzero side these
give actual unit solutions of the two sets of equations, including
admitted fields with singular $D$. No inverse of $D$ or division
by the empty reading enters.

**Replay.** I matched 19 U01, 96 finite-measure and 69 earlier
occupied sources to both commits and the previous clean build,
then reused their compiled imports. New sources came from Git into
a fresh overlay first on LEAN_PATH. Package revisions matched
manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including
Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in FockOperators SourceCAR OccupiedProjector ChiralSplit \
           FockWords ParticleColumns ParticleAdjoint CARBlocks \
           WilsonSplit FilledLine
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All ten compilations passed. I matched 76 distinct theorem names
to axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** Four-slot matrices tested 1,024 row pairs
for each CAR system. I compared 1,429 ordered words against direct
blade evaluation for seven projection models and sixteen coordinate
functionals, including odd, repeated and excess-degree tests.
All 224 pairs of filling constraints passed, including 96 at zero
vacuum. Omitting the transpose failed in 64 cases.

In eight slots I built ordinary left creation and removal on the
256 occupation masks independently of the field dual. The chart
from those masks intertwined both columns. In 22 projection examples
of ranks zero through eight in steps of two, 17 with zero vacuum,
the largest filling residual was below $4\cdot10^{-16}$.

On side two I also compared the two particle equations and both
annihilation constraints using direct augmented Pfaffians and
right contraction on 33 spectator and row choices. Flat, weakly
perturbed and commuting holonomy links included numerical nullity
eight. Maximum absolute discrepancy was below $3\cdot10^{-16}$.
These numerical tests check conventions only.

**Limits.** Filled is a pair of homogeneous constraints. The unit
norms exclude their zero solution for the stated vectors. Uniqueness
of the filled line and equality with the donor's phase choice on
every rank remain separate obligations. This review makes no
integrated, uniform or supplier claim.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
