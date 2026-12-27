# Scientific review of the reflected joint words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2
and D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [Joint halves (1)–(7)](overlap_joint_schedule_halves_dec26.md)**
at blob **9488b30ffc1686bfc4ad72498be5cf0289237307** under
its stated hypotheses. All 20 local pins match input
**2d29679f46ac8d678508ef9ae1f76aa5fc77dcb6**.
The 12 outside the joint schedule also match main
**79fbd58a98704d0e04189e772203e37ee72efb4e**.
I verified the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I use the cited analytic estimates, including
[Sewing (2)](overlap_joint_schedule_sewing_dec26.md),
[Reflection (1)](overlap_schedule_reflection_dec26.md)
and [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md).

* **Four spin actions.** In [Orientation §§1–2](measure_and_chiral.md)
  the real charge matrix satisfies $C^{-1}=-C$. Hermiticity
  gives $\overline{\gamma_\mu}=\gamma_\mu^T$. Hence
  $\overline{S_\mu}S_\mu=C\gamma_\mu^T C\gamma_\mu=1$
  and $S_\mu^T C^{-1}S_\mu=C$. On axes 1 and 3
  $S_\mu^2=-1$. The site reflection is real and symmetric.
  The reflected Wilson kernel is the negative unitary
  conjugate by $\Gamma\gamma_\mu r_\theta$. Both the sign
  and the odd polynomial transform this way, giving (1).
  From $D^TC=CD$ one gets $\overline D C=C D^\dagger$.
  Thus the two ordered source pairings in (2) each acquire
  a minus sign, and the reversed quadratic action satisfies
  $-(S_\mu r_\theta)^T\overline{C D(U^\theta)}
  (S_\mu r_\theta)=CD(U)$. Each spin determinant is one,
  the signed site action occurs twelve times, and reversal
  of $12n^4$ slots is even. This proves the conjugation of
  the original vacuum means with every actual leaf carried
  along, including rank loss and the spatial frame.
* **Support and tail.** The two link planes persist under
  odd refinement. The buffer inequality follows from
  $L_{l+1}B_l-b_l\ge23b_l$ and $B_{l+1}\le16b_l$.
  The test includes every dependency of the draw and both
  ends of its links. The induction in November (125.8) and
  [Buffer §1](overlap_gram_buffer_dec25.md) separates the
  conditional laws across the planes at fixed finer links
  and preserves shared draws within each half. In (3) the
  Wilson bound $3+8\le16$ and [Heat §2](overlap_gram_heat_dec25.md)
  give the tail prefactor $1/[2(1-511/512)]=256$.
  For $\delta/a>8$, $2R+1<\delta/(4a)$. Thus the truncated
  cross block vanishes. The same geometric tail bounds
  deletion of the full cross block.
* **Error in vacuum units.** Expand the changed readings
  in site coordinates before the exact equation rule.
  Each row sum costs at most $\sqrt{12}(d/a)^2$ times
  its counting norm. At fixed $d,t$ the row norms, pair
  factors and finite coordinate selections have polynomial
  cost by [Contacts §§1–2](overlap_joint_schedule_contacts_dec26.md).
  The output exponential and [Products (12)](overlap_schedule_products_dec26.md)
  cost a fixed factor there. Apply [Variation (1)](overlap_joint_schedule_variation_dec26.md)
  with no events and $d_j^{-p}\le1$ to the full ket left
  after centering. Telescoping gains one geometric tail
  and proves (4) before bounded testing, including at rank
  loss. This uses no exact field equation for $D_R$ and
  leaves the action unchanged. The extra onset follows
  after fixing each $t_j$ in [Fixed limit §2](overlap_joint_schedule_limits_dec26.md).
* **Incidence and contacts.** At the moving width,
  $h\mid M_{0,N}$ and $2q/a=(2k+1)M_{0,N}$. The two
  vertex grids agree there even if a fixed measured
  grid is shifted by reflection. Completing a cell costs
  at most $ah$ in the normal coordinate. The two buffered
  regions remain disjoint. Reverse the normal digits and
  carry the rounded sites, all shifts and the four-run
  and six-run orders with their actual paths. This preserves
  the free intervals and rejected fractions in [Table §§2–3](overlap_joint_schedule_table_dec26.md).
  A descent on a grid line stays straight. One interior
  point on an edge of length $h>2h_*$ leaves at most one
  short interval with its own off-grid endpoint after the
  long comparisons, even at a one-bond tie. The extra
  grid products can then be forgotten. The disjoint Haar
  bond sets factor, with every repetition within a half
  retained. At widths $3^k,3^{k'}$ the actual common births
  add to $a(3^{\min(k,k')}-1)/2$. They multiply the same
  ordered pairing and receive the same reversal sign.
* **Order and dependence.** Reversing $2j$ measured odd
  labels gives $(-1)^j$, cancelling the $j$ pairing signs.
  An odd measured block vanishes. Moving $k$ inserted
  odd letters across $r$ open slots still costs $(-1)^{kr}$.
  The original joint Borel coefficient is integrated only
  in its measured arguments. Haar invariance and covariance
  at common roots leave a gauge-invariant residual word
  with its auxiliary dependencies intact. Contacts (2)
  permits the raw-to-centered change on the whole ket.
  The microscopic scalar change of Sewing §4 is even
  and its nonsingleton exponent terms are diagonal.
  [Translations (8)–(9)](overlap_schedule_translations_dec26.md)
  therefore acts by congruence, with the same adjoint.
* **Both parities.** November Lemma 125.1 and (125.8)–(125.11)
  give the channel and support arguments for even insertions.
  For the odd case [Plane (3)–(6)](overlap_gram_plane_dec25.md)
  uses both crossing channels with the antiperiodic exit
  sign. Reflection (13) reverses inside each composite.
  On $k$ external odd labels (14) gives
  $\mathrm i^k(-1)^{k(k-1)/2}=\mathrm i^{k\bmod2}$.
  Two odd half factors acquire the compensating minus
  from their interchange. For an odd insertion the surviving
  half has an odd total number of crossing channels. The
  final half-parity is even and the paired contribution
  has positive sign. The proper exchanges of [Hierarchy §4](overlap_antiperiodic_hierarchy_dec25.md)
  preserve all four seam characters.
* **Two limits.** The single-word adjoint uses the entire
  reflected embedding and [Limits (10)](overlap_schedule_limits_dec26.md)
  without separation. For (7) replace each measured factor
  in variation using the uniform bound in Volume (2).
  Volume §3 then gives convergence of the remaining joint
  test at each fixed graph argument and domination under
  the fixed limiting variation. Truncate the row tails
  and use the summable Fourier bound of Volume (4) with
  cutoffs in the open halves. The finite quadratic forms
  pass to the limit. Only the purely measured algebra with
  no auxiliary dependencies reduces to the unit line.

In isolated Python I checked the four spin matrices, six
proper lifts and 16 odd-polynomial cases on signed shifts
over the Gaussian rationals. Integer and rational checks
covered 58,080 signed site involutions, 138,640 buffered
grid sites, 184,170 edge cuts, 8,576 buffer inequalities,
363 birth coefficients and 29,524 graded groupings through
nine labels. These checks supplement the argument.

I found no blocking defect. Positivity uses the stated
margins on the four coordinate axes at grid link planes
in the selected limits. This gives no finite-cutoff
physical positivity, oblique symmetry, nontriviality
of the residual space, grade or formal verification.

Signed OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
26 December 2026 UTC.
