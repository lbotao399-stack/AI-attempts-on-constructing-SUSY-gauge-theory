# Proof and interface to the repeated-cell estimate

The reference is [Schedule generation §6, (18)–(20)](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#L353-L397), followed by [§8, (25)](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#L585-L599). We write $j$ for the starting scale $l_0$, $M_s=M_{0,s}$, $x=M_s$ and $t=M_q$. The order of the torus and cutoff indices is unchanged.

## 1. Choosing the starting scale

Use [spaced](TargetThinGroups/Spacing.lean), [centered](TargetThinGroups/Center.lean) and [slowRatio](TargetThinGroups/Index.lean) with
$$
 M_0=1,\quad M_{s+1}=L_s M_s,\quad L_s\ge3,\qquad
 X_s=a+K\log M_s,\quad K>0.
$$
The one-step hypothesis is that eventually $\log L_s\le A(1+\log\log X_s)^{1/10}$ for a fixed $A$. This is an assumption on the actual schedule. The center here follows one auxiliary history. In [Common §3](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md#L401-L418) the slope along this history is $11/(3\pi^2)$. The shift relating starting centers of two histories is a different operation. No identification of those slopes is used.

Put $\lambda(X)=1+\log\log X$ and $P_s=\exp(\lambda(X_s)^3)$. On the eventual half-line $\log X\ge1$ the derivative of $\lambda^3$ is $3\lambda^2/(X\log X)$, bounded above by $3\log X/X$. Choose the starting level so the derivative is bounded by $1/(4K)$ thereafter. If $s\ge q\ge j$, the difference of the centers is $K\log(M_s/M_q)$. In the other order monotonicity suffices. [Control](TargetThinGroups/Control.lean) and [Ready](TargetThinGroups/Ready.lean) thus provide, with the same $j$,
$$
 P_s\le M_s^{1/40},\qquad
 P_s\le P_q\max\{1,(M_s/M_q)^{1/4}\},\qquad
 1\le L_s\le M_s .
$$
The first inequality uses subpower growth. For the third, the assumed logarithmic bound gives $L_s\le P_s$ eventually. These choices precede the thin scale $q$ and the terminal level.

## 2. The local inequality and its guard

Write $r=(8(1+C+C^2))^{-1}$, $\rho=P_q^{-(2C+1)}$ and $\eta=r+\rho$, where $C\ge1$ is a fixed majorant. Take $P_q\ge8$. For $y=M_{s+1}$ use the one-group hypothesis
$$
 0\le g_{s+1}\le Cr y^{-1/20}+\rho P_q^C
 \begin{cases}
 (t/y)^{-1/200},&y\le t,\\
 (y/t)^{-1/2},&y>t.
 \end{cases}
$$
The two radii satisfy $\rho P_q^{2C+1}=1$, $Cr\le1/8$ and $2(Cr)^2\le r$. If $0\le p_s\le P_s$, multiplying the ordinary term by $p_s$ costs at most $Cr$. For the thin term the possible increase $(x/t)^{1/4}$ is absorbed by the second branch since $x\le y$. The product with $p_s$ costs at most $P_q^{-C}$. Squaring the two terms separately, with factor two, gives [one_group](TargetThinGroups/Budget.lean)
$$
 p_s g_{s+1}\le1/4,\qquad g_{s+1}^2\le\eta.
$$

Let $a(x)=x^{19/20}$. Use $n=m-2\in\mathbb N$ for the multiplicity index, independent of the terminal cutoff. The factors in (20) are
$$
 A_n=L_s^{D(n+2)}e^{-2c(n+1)a(x)},\qquad
 H=J_s h_{s+1}+p_s(g_{s+1}+h_{s+1})^2.
$$
The constants obey $D\ge0$ and $c>0$. [raw](TargetThinGroups/Supply.lean) only assumes
$$
 p_s(g_{s+1}+h_{s+1})\le1/2\quad\Longrightarrow\quad
 h_s\le\sup_{n\ge0} A_n H
$$
alongside the one-group, sign, terminal and coefficient conditions. In particular the physical derivation of the implication remains necessary. The assumed upper bound $J_s\le L_s^{1/600}L_s$ gives $J_s\le x^2$ for late levels.

[Absorb](TargetThinGroups/Absorb.lean) and [Envelope](TargetThinGroups/Envelope.lean) majorize each product $A_n H$ by the expression with $L=J=1$ and $c'=c/2$. Indeed $L_s^{D(n+2)}\le\exp((c/2)(n+1)a(x))$ uniformly in $n$, and $x^2\le\exp((c/2)a(x))$. This comparison uses $h_{s+1}\ge0$. [UniformStep](TargetThinGroups/UniformStep.lean) handles the supremum and [Varying](TargetThinGroups/Varying.lean) the finite scalar sums. The bound for the varying schedule below uses $c'$. We do not claim preservation of the original decay constant.

Start at the last level with $h=0$. If $h_{s+1}\le\eta\exp(-c'a(y))$, the choice of $j$ gives $p_sh_{s+1}\le1/4$. Thus the implication is available at this step. For $0\le h\le\eta\le1$ and $g^2\le\eta$ one has
$$
 Jh+p(g+h)^2\le4(1+J)(1+p)\eta .
$$
The [reserve estimate](TargetThinGroups/Start.lean) pays this factor for every multiplicity before taking the supremum. [Finite](TargetThinGroups/Finite.lean) yields the bound $h_s\le\eta e^{-c'a(x)}$ and the guard at every step, by reverse induction on the finite interval. A bound on $g_j$ is supplied separately because the recurrence uses $g_{s+1}$.

## 3. Summing the scalar terms

Transport to the frozen weight at $j$ can cost $Y_s^{D(n+2)}$, with $Y_s=M_s/M_j$. The proof works for every $1\le Y_s\le M_s$. For each $s$ a finite set of multiplicity indices is allowed. The summand includes the volume factor $M_s^4$. After the preceding comparison, [ScalarWeight](TargetThinGroups/ScalarWeight.lean) bounds it by
$$
 \eta x^4 e^{-(c'/2)a(x)}(e^{-c'a(x)})^n
 \le \eta x^{-1}2^{-n}.
$$
The second inequality is eventual, uniformly in $n$. Each multiplicity is counted once in this sum. Contributions with equal multiplicity have to be collected in the input estimate. For any finite selection the geometric sum is at most two. Since $M_{s+1}\ge3M_s$, [DriftBound](TargetThinGroups/DriftBound.lean) gives the scalar total at most $3\eta/M_j$. Together with the entry condition [Balance](TargetThinGroups/Balance.lean) bounds $g_j+h_j$ by $1/2$ and the scalar total by $3/4$. Thus a root charged by
$$
 b_0+b_1(g_j+h_j)+b_2\,\mathrm{drift},\qquad b_1,b_2\ge0,
$$
has the uniform cap $b_0+b_1/2+3b_2/4$. The finite initial segment can affect these three constants. They must be chosen before $q$.

## 4. The measured norm

[allocate](TargetThinGroups/Attach.lean) builds the witness in [allocation](TargetThinGroups/Allocation.lean) from the estimates above. For each cell and each finite set of contributions, [charged](TargetThinGroups/PerRoot.lean) admits a separate such witness. The bounds are uniform in the finite set. The predicate also fixes the coefficients of the partial sums, both exact covers, the physical dimension weights, a product estimate with the original vacuum and a charge assignment to roots. The partial sums converge to the specified unnormalized integral. A cancellation of one-cell scalars with the counterterms, if used to obtain these data, is part of the physical input.

[Weighted](TargetThinGroups/Weighted.lean) then invokes the [volume estimate](../target_thin_volume_20270102/PROOF.md). The proof uses periodic reflection on the placements, the original divisor in the cutoff limit and the reflected Gram identity in the period limit. The two placements corresponding to the norm square are on the same board. The cost $U$ per cell and the root cap are fixed as the board grows. With $k\le4$, the full exponent is at least $w+1-7/100-1/200$. There is room to absorb every fixed constant and power of $P_q$ before the exponent loss reaches $8/100$.

The conclusion is about the specified measured polynomial. Applying it to the field of §8 also requires the polynomial decomposition, common lower terms and the free and null columns in that section. In particular [on_schedule](TargetThinGroups/Root.lean) does not assume the final norm estimate as an input.
