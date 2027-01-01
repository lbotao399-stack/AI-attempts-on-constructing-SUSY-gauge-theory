# The dimension-changing comparison

We use the same power series, sign index $\nu(H)=-\operatorname{tr}(\operatorname{sign} H)/2$ and Wilson frames as in [#2805](../overlap_index_transport_20270101/). A tight frame has pairwise forward commutator norms at most $1/48$. We prove the assertion for a nonempty finite spin and colour space. The construction of the individual frames also makes sense with no occupied slots.

## 1. A single extra summand

Replace the shift in direction $\mu$ by $-1$, retaining every transverse shift and all spin matrices. In the notation of U01 let $I_i$ denote an increment, so that $H=\chi(-1+\sum I_i)$. The new longitudinal increment is $2$. Put $A=\sum_{i\ne\mu} I_i$. Then $A^*\chi=\chi A$ and the Hamiltonian is $H(1)$ for

$$H(t)=\chi(1+tA),\qquad 0\le t\le1.$$

The identity $I_i^* I_i=I_i^*+I_i$ makes $I_i-1$ unitary. Thus $\|A\|\le6$ and

$$
 H(t)^2=1+t\sum_{i\ne\mu}I_i^*I_i+t^2 A^*A .
$$

The correction is positive semidefinite and has norm at most $2\|A\|+\|A\|^2\le48$. The whole path satisfies the [series bounds](../overlap_wilson_comparison_20270101/WilsonCompare/Reserve.lean) with zero error. Hence $\nu(H(1))=\nu(\chi)$. One spin matrix conjugates $\chi$ to $-\chi$, and the sign series is odd. This gives $\nu(\chi)=0$ without a rank count. See [Transverse](SplitIndex/Transverse.lean), [Positive](SplitIndex/Positive.lean), [Slide](SplitIndex/Slide.lean), [Empty](SplitIndex/Empty.lean) and [Stop](SplitIndex/Stop.lean).

## 2. A rotation that changes one shift

Suppose $R$ is a self-adjoint unitary commuting with spin, chirality and the three transverse shifts. It need not commute with $T_\mu$. Put $P=(1-R)/2$ and $B(t)=1+(e^{it}-1)P$. This is a continuous unitary path from $1$ to $R$ as $t$ runs from $0$ to $\pi$. Replace $T_\mu$ by $B(t)T_\mu$. For each $j\ne\mu$,

$$
 B(t)T_\mu T_j-T_j B(t)T_\mu
   =B(t)(T_\mu T_j-T_jT_\mu).
$$

The norm stays the same, and all transverse pairs are unchanged. Spin commutation and unitarity are verified by [Axes](SplitIndex/Axes.lean) and [Turn](SplitIndex/Turn.lean). The continuous sign-index theorem applies to the whole family. The path uses complex matrices, which is allowed by the complex projection-rank argument of #2805. No gauge configuration or gauge density is required between endpoints.

For $T_\mu=1$, take $R=-1$. A stationary longitudinal shift thus also contributes zero index. The proof in [Hold](SplitIndex/Hold.lean) uses the tightness of the original transverse shifts.

## 3. Direct sum and permutation

Fix a finite child type $P$ and an element $p$. On $P\times I$ put the original frame at $p$ and a stationary copy at every other child. The sign series respects the rectangular maps inserting a single block by [naturality](../overlap_wilson_comparison_20270101/WilsonCompare/Intertwine.lean). Reading the columns one block at a time gives the block diagonal sign. Taking the trace proves additivity. The copied frame is tight by the block norm bound of U01. Thus it has the original index.

Now multiply its longitudinal shift on the left by the matrix $R_\pi$ with identity block in row $j$, column $\pi j$. Such multipliers commute with every constant diagonal family, in particular with all spin and transverse matrices. They satisfy $R_\tau R_\pi=R_{\pi\tau}$ with the Lean permutation product. Each transposition gives a self-adjoint unitary, so §2 and induction by right multiplication of the permutation give the same index for every $\pi$. No transitivity or parity assumption is needed. The old transport occurs precisely when $\pi j=p$. See [Children](SplitIndex/Children.lean) and [Split](SplitIndex/Split.lean).

## 4. Three children and actual boundary conditions

Take $p=0$ and $\pi j=j+1$ on $\mathbb{Z}/3$. Rows 0 and 1 carry identity blocks, row 2 the old shift. After a unitary change of slot labels that carries spin and chirality exactly, require an exact longitudinal match. Allow transverse forward errors of $1/6$ each. The sum is at most $1/2$, including the endpoint. For a second tight frame the [forward error comparison](../overlap_wilson_comparison_20270101/WilsonCompare/Comparison.lean) gives equality with the permuted frame. Composing with §3 proves [trisect](SplitIndex/Trisect.lean).

Finally [original_three](SplitIndex/Original.lean) retains the regulator, links and support condition. It uses the $1/60$ bound on the original frame, its persistence under arbitrary seam phases, and the physical identification from #2805. The exact copied statement needs no hypotheses on a new frame. The perturbed version needs the stated estimates on the new shifts. It supplies no measure comparison between the original and refined links.
