# Review of punctured windows, raw contacts and one integrated mark

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap, XuGap U1.U08 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC.

**ACCEPT for the finite statements below.** I reviewed only
the eleven new Lean modules from
**097a3ed2f876e72441cccdf824c29d643b9884e1** through
**c319748c58608fe413289fcee5ff6ab1f58c6b62**,
repository tree **eabd6d5047b5de39c57d8d6e39e397413ee2b021**.
The spectral directory changed from tree
**25369b1025bfe85b78fdb5105c9fbdd43f78132f** to
**f4f06915223fe8232925a128f1bae21f69779474**.
I verified the [preceding review](spectral_integrated_review_dec28.md)
**72b07054443530b54b2390f05f376b3394dc08cf**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| SmallHeights | 2ce27b456ece651d2b403c78f9e83ad051289e26 | 6 |
| RareIntegral | 63c6016f2d24c2257ab10b60c80ab558194d35d5 | 3 |
| SmallOriginal | 0d1a2989e507bad077962fc162c60d97690b979b | 5 |
| SharpContact | f7252bef69eee29c6c499dcfd825f5f006450644 | 6 |
| FullResponse | 7434922cf36e00f2fe83fbcd655d41f2134ec534 | 5 |
| ContactVariation | ed59b56a38907975ce649c9d5701d1346f825961 | 5 |
| HighReading | 52cc54ed2823d23bb56d78140cacaee15ed08f36 | 5 |
| ReplacementBudget | 62b70bbadecdba7ef5e53882dc8cb15da2b429ea | 4 |
| BorelLine | 1d0a05cfaf2c85f72c124d4eba4b5d5f85723e53 | 4 |
| MarkedReading | 581ed9390dfb489e14eaf18a2f67daf2d63ec94f | 3 |
| IntegratedMark | 97c1f6183dce0ff75d0b9bea858c76a695f1f9a5 | 4 |

## Domain and selection

At fixed physical regulator $r$ use the original four-seam
massless Majorana half-overlap, periodic SU(2) links, even
positive side and product Haar $\mu$. Write $\rho$ for the
Wilson and collar density, $p_0$ for the empty coefficient,
$h=\rho/\mathcal Z$ for the source factor and $hp_0$ for the
vacuum probability density. The denominator is always
$\mathcal Z=\int \rho p_0\,d\mu$. A set $S$ means restriction
of the measure to $S$. Flag interpretations use measurable
sets. The first row $x(U)$ is measurable, with counting
length at most $L$ wherever $\rho\ne0$.

For $s=c^2$ the projection $E_s$ is the entire eigenspace
projection of $D^\dagger D$ at $s$. Heights with zero projector
are absent. The active spectrum is empty off gauge support.
SmallHeights uses $0<s<d$. HighReading uses $\delta\le\sqrt{s}$
at positive $\delta$. Thus the complementary punctured cut is
**$d=\delta^2$**. The $E_0$ reading is a third term
and the high side includes equality.

The last-positive-root test proves measurability of the near
event $E(d)$ even at collisions. At each fixed $U$, the finite
positive spectrum misses $(0,d)$ for all sufficiently small
$d$. The onset can depend on $U$ and $r$. For a family $W$
satisfying FiniteReading on its weighted coefficients, the
[fixed readings](../mass_gap_u02_occupied_20261228/PolynomialReading.lean)
**782949e203221ac28f1a959d1079968ed48c5cde** allow arbitrary
fixed spectator rows $l$, including mixed chirality. Their
weighted response column has continuous length
$$
 R(U)=\left(\sum_i|h(U)W_U(e_i,l)|^2\right)^{1/2}.
$$
Compactness gives integrability. The projection estimate
bounds the full variation by $L R(U)$, and the punctured
variation by the full variation times $\mathbf1_{E(d)}$.
Dominated convergence on the fixed restriction proves
full_punctured, in particular for both bare and centered
left-source words. No uniform spectral gap or assumption
that the vacuum is nonzero at each draw enters this step.

For centered fixed chiral spectators the paired bound is
$L$ times traceRoot on the paired integrals over
$S\cap E(d)$. The specialization to the
[microscopic flag](../mass_gap_u02_finite_measure_20261228/BareFlags.lean)
**7716f8fdbe00adb9b2c4de57d817b623784bc1fe** uses the
strict operator-norm chord test on any incident plaquette at
the specified site. This is the actual joint event. Neither
independence nor a small probability estimate is assumed.

## Raw contact and high pair

I traced the
[ordered contact recursion](../mass_gap_u02_occupied_20261228/ContactRecursion.lean)
**36f9a5488549f51895cce8bccbf7feca0a88677d** and
[source restoration](../mass_gap_u02_occupied_20261228/BareCharacteristic.lean)
**c7b04ad6ac4a5f5a9b958a5d7dbd364c808b99f6**.
The subtraction in the prepend formula contributes $-C=C^{-1}$.
With $G_s=x E_s C^{-1}y^T$, the raw minus centered weighted
two-slot reading is $hp_0G_s$ at every height. Only for $s>0$
is the centered reading itself $hp_0 A_s$, where
$$
 A_s=x(s^{-1} E_sD^\dagger-E_s)C^{-1}y^T .
$$
The centered coefficient at zero remains undivided. The
contact vanishes for opposite chiralities. These statements
use left-source order. Conversion to field order reverses
the sign at degree two.

For any fixed second row $y$, the contact variation costs
at most $L\|y\|$ times the original vacuum probability of
the event, and the positive high centered variation costs
at most $L\|y\|/\delta$ times that probability. The
[empty paired weight](../mass_gap_u02_occupied_20261228/PairedWeight.lean)
**b6bcdd9d8348653b98657ce092d0f632bd51e3b1** has integral
one on the whole space. These estimates do not price the
full zero-mode source by vacuum probability.

## Mark beside an uncut word

Let $W$ now be centered, and let $y,l$ be fixed chiral
lines and a fixed list of such lines, with both signs
allowed. Write $M(A)=\int_S hP_U(A)\,d\mu$ for the
paired integrals. Write $T_M$ for traceRoot and
$B_M(q)=\sum_{A\sqcup B=q}\sqrt{M(A)M(B)}$ for complementary
assignments of the occurrences of $q$. The theorem marked_integral
proves integrability and
$$
 \int_S h\, |W_U(l)| \sum_{s>0}|w(U,s)A_s|\,d\mu
 \le L\left[
 H T_M(y::l)+K\sum_i\|l_i\| B_M(y::l_{\widehat i})
 \right].
$$
The mark must be measurable along every measurable height
choice and bounded on each positive spectrum by
$\min(H,K\sqrt{s})$ for nonnegative constants $H,K$.
For sharp cuts at a measurable $\delta(U)\ge\delta_*>0$
the constants are $1,\delta_*^{-1}$. BorelLine supplies the
measurable representative using the extended overlap and
the full projection selector. Equality to the physical line
is needed only on the active positive spectrum.

The [pointwise estimate](MarkedRemainder.lean)
**c48bac4fb3bf9a806625361af1ce4bcde07725a9** prices the
projected first slot by the cap and uses the slope only
after deleting a spectator. The remaining order and repeated
occurrences are preserved by eraseIdx and map. The two
positive bounds on that same $S$ then use the original
paired first moments separately. The factor $h$ occurs
once, even when the residual word saturates a kernel.
For an empty spectator list the replacement sum is zero.
No inverse of a residual coefficient is used.

## Independent replay

I extracted the eleven sources with git show and matched the
250 previous U01 and U02 sources and 34 previous spectral
sources against the earlier review builds. I reused their
compiled imports in a fresh scratch overlay. The package
revisions matched manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. I ran
Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in SmallHeights RareIntegral SmallOriginal SharpContact \
           FullResponse ContactVariation HighReading ReplacementBudget \
           BorelLine MarkedReading IntegratedMark
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eleven passed. I matched 50 distinct theorem names to
reports listing only propext, Classical.choice and Quot.sound.
The reports agree with the author's logs.

**Diagnostics.** Using in-memory scripts with
`OPENBLAS_NUM_THREADS=1 python3 -I -B -W error -`,
I compared direct centered exterior readings and raw
bordered Pfaffians in 81 eight-coordinate paired examples
(NumPy seed 281813). All 865 weighted contact and 640
positive-height identities agreed to within $5\cdot10^{-15}$.
There were 2,835 checks of the punctured, origin and high
split. Using the same numerical threshold on $s$ and on
$\sqrt{s}$ instead gave 335 cases of nonzero overlap of the
two windows. Under a finite weighted law with 17 restrictions,
all 85 contact, 595 high, 1,700 punctured and 816 marked
bounds passed. I found 112 nonzero marked readings with
zero vacuum and 155 cases where dropping the replacement
cost would fail the pointwise estimate.

I also tested the limit order in exact rational mixed
blocks with $c=2m/(m^2+1)$ for $m=2^j$, $1\le j\le24$.
I included the matching four-slot block to fix the vacuum
orientation, since the isolated four-slot charge Pfaffian
is $-1$. On a one-state law the mixed pair gives normalized
modulus $(m^2-1)/(2m)$ in the window $d=2c^2$ but disappears
at $d=c^2$. These are toy checks of the algebra. They
illustrate why the fixed-regulator argument supplies no
common rate and make no claim of realizing these blocks
by physical links.

**Limits.** The contact and high estimates are quantitative
in the stated row norms and threshold. The punctured limit
holds at fixed regulator. The marked and joint rough estimates
retain their paired-integral costs. Their control along the
physical sequence, multiple marked lines, varying spectator
histories and uniform shrinking bounds are separate tasks.
No U08 completion, mass gap, grading or external refereeing.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
