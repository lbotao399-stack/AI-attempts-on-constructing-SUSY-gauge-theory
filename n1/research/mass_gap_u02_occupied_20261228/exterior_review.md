# Review of the exterior source action and the two graded copies

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite algebra below.** I reviewed the eleven new
modules from **20733612f21e39aa8f954d9c5eda1884b61eb5ec** through
**3b7161d5e4678952807d2fcec42c72c7f63823b2**, occupied directory
tree **52bc96dca15b5957b78be69841c5f40a08f6227a**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| SourceExterior | 7b69bc94a843706118b234772d6e81bbfa1bcf28 | 6 |
| ExteriorContact | 4e6f03ce69989446054586eaee1894e761726856 | 5 |
| ExteriorReplacement | 6e9e9ee020fb9051adf49b1693c67e3655131f76 | 4 |
| ExteriorEquation | 15777b630ec0ff538f9482ea0cf37251e9366c87 | 3 |
| CenteredAction | 0642e278b4afa0737de38f430d9871f6a1e6e04f | 8 |
| ExteriorParity | 001e554359817d189ac3598d461246632621353e | 6 |
| DoubleBra | 2450c6721842e72639a316fc8bdfa33e2e4024d2 | 6 |
| CenteredEquation | 4fa1b67656fc686a6f1c6c984f421085b2f0ea1b | 4 |
| CrossedKernel | 8f3cab5c0429e9f4895ea2e27eca1c2674704b8f | 5 |
| GradedCopies | ede4c2be6a5297fa52b0d699feef773623a04a6e | 5 |
| SourceBracket | 0f0b3d8c8d0bad00d06a305540bad06e01294133 | 8 |

**Inputs.** I checked the [literal U01 regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral input](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and
[earlier finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **9f192c0e99c811f92d046ea3d4cb5bb7fa188e92**, particularly
AlternatingRows, PhysicalContact, EquationUnits and MassBreaking.
I compared conventions to [occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** and
[Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
**d9abbdc1ba3f43b8fa719d4d302433128f12b480**. The Lean configuration
retains U01's four antiperiodic spin seams. Only algebraic conventions
are compared with the temporal-seam presentation in occupied words.

**The actual functional.** At side $n\ne0$ the algebraic dual element
$W_m$ is the alternating extension of the original undivided
fieldWord for all degrees, with the given site, spin and color order.
Its value at one is the original Pfaffian. Blades determine the
functional. The empty blade and odd degree are accounted for.
No normalization by $W_m(1)$ or full-rank assumption enters.

Write $R(u)$ for right exterior multiplication and $L(z)$ for right
contraction. The pairing is bilinear. Moving $L(z)$ through the last
$R(u)$ gives $z\cdot u-R(u)L(z)$ as operators, with the scalar
multiplying the identity. The deletion sign and the sign of returning
$u$ to the deleted position cancel. Thus every term replacing an
earlier row has the same minus sign after the last contraction.
On $\rho_\beta(U)\ne0$ the prior undivided contact then gives
$W_m R(zCD_m)=W_m L(z)$ on **every** bra for any real $m$.

**Centered sign.** With $C^T=-C$ and $C^2=-1$, put
$x(u)=R(u)+L(uC)$. The operators $x$ anticommute and square to
zero, with mixed anticommutator $\{L(z),x(u)\}=z\cdot u$.
On the empty bra the second slot contributes
$(vC)\cdot u=-uCv^T$ to the field-order pair $(u,v)$, multiplying
the vacuum. This cancels the raw contact at $D=1$. Converting the
whole pair to left-source order reverses its sign, as required
when removing the source contact $C^{-1}=-C$ from occupied (2).
The CAR statements are algebraic. A Hilbert adjoint for $x$ in
an occupied representation would require a separate identification.

For $W=W_0$, $D$ the actual half-overlap and $B=1-D$, the admitted
identities are

$$
 W L(z)=W R(zCD),\qquad W x(f)=W R(fB),\qquad
 W x(fD)=-W L(fBC).
$$

The last follows from $DB=BD$. These are identities immediately
against $W$. They do not permit simultaneous replacement of every
$x$ in a word by $R(fB)$.

**Two copies.** The doubled functional is $W(a)W(b)$ at one field.
Evaluation at $(1,1)$ and the two precompositions have the indicated
order. The second odd action sends the arguments to $(Pa,Tb)$ with
$P$ the parity involution. Two such actions cancel the parities,
and a first-copy odd action crosses the second with a minus sign.
For scalar anticommutators $\{A,T\}=a$ and $\{B,T\}=b$ the ordinary
quadratic commutator is $[AB,T]=bA-aB$. I also checked the matrix
identity independently. For $M=CD$, $D^TC=CD$, $[\Gamma,C]=0$ and
the half-overlap relation give
$B^T\Gamma M=CB\Gamma D=-CD\Gamma B=M^T\Gamma B$.
This is transpose symmetry. The double itself is bilinear and does
not perform complex conjugation or the partner assignment in Square.

**Replay.** I compared the sources of all 19 U01 and 96 earlier U02
modules with both commits before reusing the reviewed compiled files
in a fresh directory. I extracted only the eleven new sources from
Git for compilation. LEAN_PATH began with the fresh directory and
continued with the same package build paths as the author. Package
revisions matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in SourceExterior ExteriorContact ExteriorReplacement \
           ExteriorEquation CenteredAction ExteriorParity DoubleBra \
           CenteredEquation CrossedKernel GradedCopies SourceBracket
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eleven compilations passed. I matched 60 distinct theorem names
to axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** Seven four-slot paired projection examples
over the Gaussian rationals gave 560 contact and CAR cases and 1,204
comparisons of raw and centered words against direct creation and
removal on the occupied wedge. I used the local $\operatorname{Pf} C$
normalization of occupied §2 and the field-order phase $i^k$. They
included 34 nonzero centered words with zero vacuum. I also checked
63 finite examples of Square with its chirality signs, including
repeated tests, and 208 graded anticommutators and 2,240 quadratic
commutators by integer matrices.

On side two with the four spin seams, I compared 66 numerical
centered source coefficients computed from augmented Pfaffians to
paired occupied minors. Flat, weakly perturbed and commuting
holonomy links included a case of nullity eight. The maximum
absolute discrepancy was below $10^{-15}$. The examples check
signs and conventions only.

**Limits.** This acceptance covers the exterior action, fixed-link
equations, graded copies and bracket rules. It does not establish
the full occupied identification or Square (1), paired positivity,
an integrated bound, uniformity, or a complete supplier. The
remaining source comparison needs the actual phase and partner
relations across ranks and a proof of the all-list identity.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
