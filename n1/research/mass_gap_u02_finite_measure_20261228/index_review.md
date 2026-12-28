# Review of the signed overlap index and finite measurable flags

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT within the finite scope below.** I reviewed the twelve new Lean
modules from **0d8a8e01643fa4ca8f8c1e2c6bad5fb9dda78013** through
**0c5029cd3daee5f12ce31e49e463646d5c89cb3a**. The U02 directory changed
from tree **6482ccd3785c5e21326483598d7a23d8da38fe5e** to
**1abe4446d6ba8e1a3de4bb001bab4d01c6e6115d**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| ProjectorTrace | bd7725a6f83e02dc2b2f5d3b3c8822aa0982a0f2 | 3 |
| EvenModes | 365e6310e3526e6a2bb8995e9e520e1f82bc61ad | 4 |
| AxialPlane | 714438f5ef30ba45155f585cbe5606ac635ad3b4 | 7 |
| AxialKernel | ceb0cfcc2e81c2493864558f4d3ac0d12de35c29 | 4 |
| AxialTrace | afef07c808e7f5c5b64baa6e181064ebafe1c9a9 | 4 |
| ChiralCount | 8fb254e16fb0727713cf7bc9a0e946188b9eb5e3 | 6 |
| ChiralModes | 911c5735ecfdba53281b932c9383d2034e7004a9 | 6 |
| OverlapIndex | cca5401c957699e572a805a701c7e94302e058e6 | 6 |
| IndexSector | d46bd5df7c5ef0b80e392c9d93b2d9361f89ad4d | 6 |
| FiniteFlags | 266a6d5b874cdced562799a9b0f933029a07271e | 4 |
| OriginalDecomposition | c40c190060b442707d87ec961022d96b72e55bc9 | 4 |
| BareFlags | 7716f8fdbe00adb9b2c4de57d817b623784bc1fe | 5 |

**Inputs.** I checked the all-four-antiperiodic [U01 definitions](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4** and
[admitted spectral and gauge results](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** against the prior U02
[symplectic reality](vacuum_review.md), [source contacts](contacts_review.md)
and [mode decomposition](mode_review.md). I compared the sign with
[measure §§7–8](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13**, the fundamental norm and
cap with [gauge weight §1](../overlap_adjoint_20261205/gauge_weight.md)
**b48862a87ad76d1e70707bb647f582671a73238f**, and the bare site
predicate with [startup §1](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
**71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.

**Projectors.** At nonzero gauge density the chirality $\Gamma$ and
Wilson sign $S$ are Hermitian involutions. For the actual half-overlap
$D$, the matrices $H=\Gamma D=(\Gamma+S)/2$ and
$Q=\Gamma(1-D)=(\Gamma-S)/2$ anticommute and satisfy $H^2+Q^2=1$.
The spectral reciprocal $G$ takes value zero at zero and satisfies
$HG=GH$, $HGH=H$. Thus $P=1-HG$ is idempotent, with image precisely
$\ker H=\ker D$. This argument allows singular $D$.

Cyclicity and anticommutation give
$\operatorname{Tr}(QHG)=-\operatorname{Tr}(QHG)$, so the complement
drops out of the axial trace. Both cross terms between $P$ and $1-P$
vanish for $Q$. The idempotents $(P\pm QP)/2$ map onto the respective
$\pm1$ eigenspaces of $Q$. Indeed, $Qv=\pm v$ gives $H^2v=0$ and
Hermiticity gives $Hv=0$. On this kernel $Qv=\Gamma v$. The reverse
inclusions follow directly. Factoring an idempotent through its range
identifies its trace with complex rank without choosing oriented bases.

**Counts.** For $T=1\mp Q$, symplectic reality and Hermiticity make
$-JT$ skew in the ordered slots. Since $J^2=-1$, the previously proved
even radical dimension gives even complex dimensions $n_+,n_-$
separately. Consequently nullity $k=n_++n_-$ and the signed index
$j=n_+-n_-=\operatorname{Tr}Q$ are even, with $|j|\le k\le 12n^4$.
This argument establishes no divisibility of $j$ by four. The continuous
axial extension agrees on every admitted field, so intersecting each
measurable nullity sector with the trace level set gives the measurable
index sector. The vacuum law concentrates at $(0,0)$.

**Flags and sources.** A finite family of measurable sets gives a
unique Boolean pattern per field, including repeated or dependent
events. Integrability of the source density licenses the indicator sums.
The decomposition retains every $k$ from zero to the slot count, every
integer $j$ from $-k$ through $k$ and every pattern. Each contribution
integrates the original gauge-weighted word against link Haar with
the same global denominator. Vacuum-null sets stay in the source sum.
No independence, conditional probability or nonzero mass of a part
is assumed.

The bare flag at $x$ tests the four corners of each positive plaquette
with $\mu<\nu$, including wraps. It is open by the strict condition
$\|1-U_p\|_{\mathrm{op}}>t$. Equality is unflagged. The admitted
fundamental bound excludes every flag at $t\ge 1/120$. For requests
in the continuous-representative domain and covered added tests,
the inserted density is integrable. The contact keeps the final
equation and the signed sum with replacements in their original slots
inside each restricted integral. The unrestricted contribution_contact
equality alone is an identity of Lean's total integral.

**Independent replay.** I compared all 19 U01 and 50 prior U02 module
sources to both commits before reusing their compiled files in a fresh
directory. I extracted the twelve new modules directly from Git and
put this directory followed by the pinned package build paths on
LEAN_PATH. I verified the package revisions against manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683** including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. With Lean 4.19.0
(6caaee842e94) I ran serially

~~~~sh
lean --version
for mod in ProjectorTrace EvenModes AxialPlane AxialKernel AxialTrace \
           ChiralCount ChiralModes OverlapIndex IndexSector FiniteFlags \
           OriginalDecomposition BareFlags
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All twelve modules passed. I matched 59 theorem names with their
axiom reports using only propext, Classical.choice and Quot.sound.
Independent exact arithmetic checked the projections, traces and
counts on 56 small symplectic reflection examples. These include
indices of both signs and zero index at nonzero nullity. They test
the algebra only. Rational SU(2) link tests on sides two and four
checked 1,632 plaquettes and all 272 site incidences, including
threshold equality and four full pattern enumerations on side two.

**Limits.** This review supplies no index classification beyond these
identities, discrete axial protection, joint estimates across scales,
rare-event tails, cutoff or volume bounds, or U02 completion.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
