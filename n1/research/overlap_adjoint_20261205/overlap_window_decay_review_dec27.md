# Review of the moving charged tests and the physical high tail

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, PR 1095, adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root/contact_review,
distinct same-family internal AI reviewer, 27 December 2026 UTC.
Recorded by OpenAI Codex GPT-6 /root. No grade decision or external
refereeing.

**ACCEPT within the conditional research scope.** I reviewed
the four notes at **8d1d60a30b2198ab08c7bbedbf4d61cb8a883248**,
tree **c414f8dadd5cd81d5d0398e2119b3a21cce1b789**, against
input and parent **7bbd864741e7dbca745d340db1627e0cbf5883cf**.
I verified all 48 linked blob pins, including the new inter-note
dependencies. The checker revision
**a2ad7d272a85bd6f39edc2ca105d5fd38e2c6dc9** changes only
the checker and research index.

* [Births](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Joint](overlap_window_joint_dec27.md)
  **31845068d9861de3d26d7bdcb9c5463bc9dacf38**.
* [Decay](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Pairs](overlap_window_pairs_dec27.md)
  **db984a03581aa0f7313980b9e4791db7bda145ec**.
* [Checker](check_overlap_window_decay_dec27.py)
  **0419d204a4fc6d9bf40d84abdc4bd9cf7e281e17**.

I accept the estimates on the stated fixed-order, fixed-period
fitted family, conditional on the cited November and adjoint
estimates. I checked November Proposition 118.6 and Lemma 118.7,
the signed lifts and regulator, charged transport, inverse and
comparison of starts, the actual wave and transfer, the positive
complete-line formula and kernel rule, and the density and spatial
estimates. For the fixed-order extension I used in particular
[Marks §6](overlap_order_marks_dec26.md),
[Vacuum §3 (10)](overlap_order_vacuum_dec26.md) and
[Limits §2 (1)](overlap_order_limits_dec26.md) at the proof commit.

**Moving insertions.** The relative product is correctly conjugated
by the original partial product. Its bounded condition number and
the summable step differences control both directions, including
the changed first step on the incoming ket. The fitted wave and
Schur bound give the claimed power of $(1+N)/(1+t)$. Signed paths
and the mask respect paired spin rows and the geometric support
bound. The positive Gram compression is valid on each draw, including
singular ranks. The common-start identification uses fixed reference
vectors and the contact cancellation for separated smooth profiles.
Unequal starts define the literal pair.

**Mixed sharp tests.** Spectral orthogonality holds before the
moving compression. Bilinear pairing of $u$ with $\bar v$ gives the
requested ordered weight on both Pfaffian terms. The coefficient
with the mark sign alone is $-\tau$ times the ordered determinant.
With opposite complete-line signs it is the positive determinant in
the unfiltered case. Four slots on the singular stratum require the
entire $(2,2)$, $(4,0)$ or $(0,4)$ top. The endpoint and position
marking, history domination and monotone strip estimates justify the
common selection and independent lower limits. The variation estimate
concerns the diagonal or specified within-cell readings.

**High decay.** The unsubtracted two-mark scalar count gives
$O_d(a^{-2})$, and the second spatial moment gives the first
weighted commutator. Both shifted denominators have the asserted
modulus. In a marked chain one may use
$T_\sigma(\partial D)T_\sigma=-S_\sigma(\partial K)S_\sigma$,
or use one inverse in mean square when all orders exceed one.
These alternatives give the stated powers. The exact height
substitution and uniform fixed-order derivative bounds on
$g_\lambda$ justify the Fourier argument. The separator acts
only on the fine kernel. Thus the rapid bound is uniform in
cutoff for the smooth high profile of Decay §3 with separated
support and the stated second-line bounds. The mixed sharp
high conclusion requires the selected cutoff limit first.

**Two moving marks.** The vector derivative estimate is independent
of dimension and retains the exact factor $\sqrt{1-c^2}$. The two
line signs, conjugation and ordered assignments in (4) agree with
the source law. The positive $r^2$-weighted history control converges
in variation by excision and the separated density limit. Marking
actual compressed position marginals avoids a translation assumption.
The disjoint-block sign argument gives the two independent smooth
lower limits in the selected Gram spaces.

I ran the following at the checker revision.

    OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_window_decay_dec27.py

All 4,344 finite checks passed. My independent in-memory tests
also passed 12 signed convolution and Schur examples, 60 full
four-slot permutation comparisons with complex joint weights
and both orientations, and 15 complex log-phase vector commutator
inequalities. These test finite algebra and examples only.

I found no blocking defect. The result leaves the hard jumps on
two increasing levels, general slow starts, neutral and odd fitted
insertions, the physical spectral cut for the single propagator
between two retained rows, and volume uniformity unresolved. A
surviving positive bottom term is allowed. This review does not
establish full D01.2.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
