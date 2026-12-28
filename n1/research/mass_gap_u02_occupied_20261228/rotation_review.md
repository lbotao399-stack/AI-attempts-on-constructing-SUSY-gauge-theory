# Review of the two-copy rotation for chiral pairs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite rotation below.** I reviewed the ten new
modules from **e58e123c38ee6e0d67bc2bb8d1f29036715911a4** through
**bce4086bf6c520ff2cc2a9871210216b2640bb33**. The occupied directory
changed from tree **52bc96dca15b5957b78be69841c5f40a08f6227a** to
**74e468213d86470839417bae232fcafec62e82e6**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| TwinRows | e3b7a383dcabac73a12823e0f70c662c4aa2fa1f | 7 |
| CrossedEvaluation | cc89d6f244169bfb68dded7b95fb0a6a0b3d29d6 | 4 |
| CrossedAction | 6daad65e73bd3a4f857375c19e413d37a8c127da | 4 |
| PairLadder | 993eb9d687217fb41e383423ef8413145966b399 | 7 |
| PairRotation | 86f9fb0fb712fd7f86cd2e5b8013a9088bb880c7 | 3 |
| CoupledPairs | 004bd007e62718966459526c27e5415e87a6d16e | 3 |
| CrossedRule | 5fe87965eb6363129749c658f7e678853ed1d28f | 2 |
| CrossedBracket | f207875bfbd25a7c3024a17f8ed680b1515530fa | 4 |
| ChiralPartners | dfa113d92f933272c73ef77bdb9c071c1df21430 | 7 |
| LineRotation | 3720dc5f4fefdebbc1ab0ba399ee116575ac30ce | 3 |

**Inputs.** I checked the [U01 finite regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral input](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25**,
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7** and
[exterior action](exterior_review.md) above. I compared
[occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** and
[Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
**d9abbdc1ba3f43b8fa719d4d302433128f12b480** for signs only.
I read the [dagger erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4** at
**b0cfa2f68c8639206dc38b6de6a1a28454df1d5c**. The reference ket
satisfies $X_i\Omega_+=0$, since its plus slots are full and
minus slots empty. The adjoint kills the bra. The rotation itself
uses the algebraic dual and needs neither a Hilbert adjoint nor a
change of spin seams.

**Invariance.** Write $W$ for the actual undivided massless
functional, $x$ for the centered action, $b$ for right contraction
and $P$ for parity. The second copy precomposes the first bra with
$P$. For $G$ the sum over $u=\Gamma_{i,*}$ and $v=e_i$ of
$x_1(u)b_2(v)-b_1(u)x_2(v)$, each summand acts on a bilinear
functional $Y$ at arguments $a,d$ by

$$
 Y(b(u)Pa,x(v)d)-Y(x(u)Pa,b(v)d).
$$

Both minus signs from moving parity have been included.
Evaluation at $(1,1)$ kills this expression for every $Y$.
Conversely, on $Y=W\otimes W$ the summed expression vanishes at
all arguments for $n\ne0$ and $\rho_\beta(U)\ne0$. In probe
coordinates the difference has matrix
$M^T\Gamma B-B^T\Gamma M$ with $M=CD$, $B=1-D$.
The crossed kernel is symmetric by the admitted half-overlap
identity. The probe pairing is bilinear. Thus the linear functional
$F(T)=(T(W\otimes W))(1,1)$ kills every $[G,T]$ with both
copies at the same gauge field. This does not require $W(1)\ne0$.

**Rotation.** The two ordinary commutators $[G,x_1(f)]$ and
$[G,x_2(f)]$ give respectively $x_2(f\Gamma)$ and $x_1(f\Gamma)$
with positive signs. I checked the slot signs $+,-,+,-$ in
$g=Kf=\bar fJ_{\rm spin}$. The partner squares to $-1$, preserves
the bilinear dot product up to conjugation and commutes with
matrices fixed by the real structure. Both rows have the same
real chirality $s$ with $s^2=1$. In the stated operator order put

$$
 p=-s\big(x_1(f)x_1(g)+x_2(f)x_2(g)\big),\qquad
 q=-\big(x_2(f)x_1(g)+x_1(f)x_2(g)\big).
$$

The derivation law gives $[G,p]=2q$ and $[G,q]=2p$. Hence $p+q$
and $p-q$ have weights $+2,-2$. Products add the weights without
reordering. On a prefix of weight $2j$ the inductive phase is
$i^j i^r$ for a remaining list of length $r$. The two extensions
use $i^{j+1}$ and $i^{j-1}=-i^{j+1}$. Averaging recovers $p$
on the left and $i q$ on the right. The empty tail follows from
vanishing of every nonzero weight under $F$. Starting at the
identity proves $F(\prod p)=i^\ell F(\prod q)$ for any ordered
list of length $\ell$, including empty lists, repetitions, zero
tests and nonorthogonal rows.

**Sign check for the intended comparison.** In field order each
same-copy pair contributes $-s$ because a length-two word has
source phase $-1$. Moving the second copy right within $q$ gives
$x_1(g)x_2(f)-x_1(f)x_2(g)$. In an ordered product, collecting the
copies costs $(-1)^{\ell(\ell-1)/2}$. Since $Kg=-f$, both
branches carry a minus when their second row is expressed as
the partner of the first. For even $\ell$ the combined sign cancels $i^\ell$.
Odd singleton words vanish by parity. This bookkeeping explains
the relevance to Square. The rotation proves neither conjugation
of the full functional nor positivity of the paired words.

**Replay.** I checked the 19 U01, 96 finite-measure and 11 earlier
occupied source files against both commits before reusing their
reviewed compiled dependencies. I extracted the ten new modules
from Git to a fresh directory. LEAN_PATH began there and continued
with the same package build paths as the author. Package revisions
matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in TwinRows CrossedEvaluation CrossedAction PairLadder \
           PairRotation CoupledPairs CrossedRule CrossedBracket \
           ChiralPartners LineRotation
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All ten compilations passed. I matched 44 distinct theorem names
with axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** I formed the two graded copies directly on
256 basis pairs for four slots. Seven paired projection models and
74 ordered lists gave 518 rotation tests. All matched both direct
operator moments and separate signed expansions. They included
385 cases with repeated labels and 20 nonzero cases with
zero vacuum. I also checked 45 numerical examples using occupied
minors on side two with four spin seams, on flat, weakly perturbed
and commuting holonomy fields including nullity eight. The maximum
absolute discrepancy was below $10^{-18}$.

**Limits.** These checks illustrate the finite signs. Full Square (1)
still needs the actual singleton conjugation, expansion and paired
positivity arguments. This review carries no integrated estimate,
uniformity, continuum statement or supplier decision.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
