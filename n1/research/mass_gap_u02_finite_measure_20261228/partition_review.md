# Review of strict positivity of the finite massless denominator

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite denominator and empty request.** I reviewed
the following eight Lean modules from
**3b733665d75a0072a5a96e8b9fe259429cfcb7f1** through
**899908736aa9aeb2c85b2e80847705911a95a008**. Their directory
at the reviewed head has tree **da6972e489a46f7c71ce4aa8c9b37d08c32bb27a**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| FreeShifts | dfc0c426c204d63250c959ccfb9272558e1b6d63 | 5 |
| Antiperiodic | 3e1e157a27c0d8bceea6726e2575494c16c970ec | 4 |
| FlatClifford | c364f86cd565be5d6d7eb199ffd5f24f3cfaefe9 | 11 |
| FlatKernel | e5f986d80b96a990759131e075846cf3bfd0b915 | 6 |
| FlatPolar | 01bc8891ab947a0b7faf7fbdb4f7f41ca833d8de | 7 |
| FreeOverlap | 0df37bb5018a5b1543dcb1fe5eda347df74a4d8a | 4 |
| HaarSupport | ec90fce025943a66eb44e7b65d85f4d8f7c6cdd8 | 10 |
| PartitionPositive | 3822b56a71cbcc8783103e6e38c367d415a78698 | 9 |

**Inputs.** I checked the actual regulator and its Haar, source and
vacuum definitions in the [U01 input](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**, the
[admitted spectral](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25**, and the
[oriented vacuum](vacuum_review.md) in the prior U02 tree
**01fa500377c6a74d99ed483157ea0e696a641eeb**. The comparison
is with [gauge weight §1](../overlap_adjoint_20261205/gauge_weight.md)
**b48862a87ad76d1e70707bb647f582671a73238f** and
[measure and chiral §5](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13**. The proof uses
the literal four-axis antiperiodic shifts of U01.

**Flat kernel.** At identity links each shift advances the
argument with the seam sign at the starting site. Shifts in
different directions commute because each preserves the other's
seam. From coordinate zero the first $n-1$ advances have no
wrap, and the last one supplies exactly one minus sign.
Commuting powers gives $T_0^n=-1$ at every site. A vector killed
by the first centered difference satisfies $T_0^2 v=v$ by
unitarity. Even $n$ therefore forces $v=0$, including $n=2$.

In the flat Wilson matrix $X$, the even and odd parts commute
and have opposite adjoint parities. The distinct odd summands
$B_i$ anticommute by the Clifford relations. With $B=\sum_i B_i$,
$B_i^*B+B^*B_i=2B_i^*B_i$, so $Xw=X^*w$ forces each difference
to kill $w$. The first axis suffices. Normality gives commutation
of $\Gamma$ with $H^2$ and thus with the radial series $R$,
including its factor $1/16$. The products $\Gamma P$ and
$P\Gamma$ for the actual polarity are respectively $XR$ and
$X^*R$ at the identity links. A zero of the half-overlap would
give eigenvalue $-1$ for both products by unitarity. Taking
$w=Rv$ first gives $w=0$, then $-v=Xw=0$. No invertibility of
$R$ or of the massless overlap on arbitrary fields is assumed.

**Haar and normalization.** The prior is the normalized Haar
on the actual compact SU(2) group and the finite product on
links. Both assign positive measure to nonempty open sets.
At the identity plaquette the unnormalized collar integrates
the square of the continuous bump, positive at the identity.
This establishes the required nonzero gauge density at the
flat configuration independently of the fermions. The existing
sign and unit criterion now give a strictly positive flat vacuum.

The real weight casts to the exact complex signed integrand.
At zero gauge density this follows by multiplication by zero,
and elsewhere by vacuum reality. The U01 continuity argument
applies to the weighted word on the entire compact configuration
space. Its nonnegativity, continuity and strictly positive
flat value license the open-set integral argument. No positive
measure is assigned to a singleton in this reasoning.
The integral cast identifies the result with the original
actualU1VacuumDenominator. Only after proving its strict real
positivity and nonvanishing does actual_normalized invoke
expectation_empty. Its emptyRequest is definitionally the U01
actualU1EmptyRequest.

**Independent replay.** I verified the package revisions against
manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683** with Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. In a fresh temporary
directory I reused the compiled 19 U01 and 22 earlier U02 modules
after comparing their sources to both commits. I extracted only
the eight reviewed new modules from Git and put this directory
followed by the pinned package build paths on LEAN_PATH.
With Lean 4.19.0 (6caaee842e94) I ran serially

~~~~sh
lean --version
for mod in FreeShifts Antiperiodic FlatClifford FlatKernel \
           FlatPolar FreeOverlap HaarSupport PartitionPositive
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eight compilations succeeded. All 56 theorems matched
their axiom reports, using only propext, Classical.choice and
Quot.sound. An independent in-memory NumPy check passed for
32 signed cycles including odd-side controls and 140,352 flat
momentum blocks over even sides two through sixteen.

**Limits.** The result holds separately at every actual finite
stage. It supplies no uniform lower margin, pointwise absence
of massless zeros away from the flat field, full sector and
flag treatment, general source-contact normalization or continuum
limit. It does not complete U02.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
