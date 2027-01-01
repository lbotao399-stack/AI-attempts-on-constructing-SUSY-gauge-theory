# Sparse running on the original labels

**Scope.** Adjoint overlap. Conditional Lean construction and gap implication for [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), Group 5. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Input revision [97a850389f26e8f8401920bbd84a6fbe49f732cf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/97a850389f26e8f8401920bbd84a6fbe49f732cf). The [review pointer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8256408586) from Hope7Happiness identifies two important constraints. The generator can be nonsemisimple, and its dimension can depend on the selection.

## 1. The finite observation

The [original running theorem](../overlap_adjoint_20261205/overlap_running_witness_dec25.md), Theorem 2, predicts a nonzero leading coefficient. The [existing leaf](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Running.lean) encodes this limit. We isolate less information sufficient for the trace argument.

Fix a selection $s$ of zero energy for one candidate theory. Write $p_i=s.p(i)$ and $c_N=s.c(N)$. Choose tests $f,g$ with time-ordered supports and $h>0$, and keep these choices fixed. Set $r_m=\exp(-hm)$. Evaluate the two names $n.\varphi,n.\bar\varphi$ on the tests dilated by $r_m$. At the original period and cutoff $(p_i,c_N)$, take the ordered pair integral $W_{12}$, the single integrals $W_1,W_2$, and the vacuum $Z$, with the same renormalization. Define

$$
 D_{miN}=W_{12} Z-W_1W_2,\qquad B_{miN}=r_m^2|Z|^2 .
$$

The exact formula [ordered](SparseRunning/Raw.lean) follows from the original two-point formula and nonvanishing of the vacuum. In particular, $B>0$ and $D$ is invariant under a change of the common subtraction. For the normalized scaled pair $b_{miN}=r_m^{-2}\operatorname{corr}_{p_i,c_N}$ one has $|D_{miN}|=B_{miN}|b_{miN}|$. No absolute value is taken inside the original integral.

Let $d$ be the dimension of the parity-even part of `T.dim 6` in this selected theory. Use $k=\min(21,d(d+1)/2)$. Here and below, “frequently” means cofinally in the indicated sequence. [The two tests](SparseRunning/Native.lean) are

1. For every $\varepsilon>0$ and $M$, there is $m\ge M$ such that frequently in $i$, frequently in $N$, **all** $0\le j<k$ satisfy $|D_{m+j,i,N}|<\varepsilon B_{m+j,i,N}$.
2. For every $0<\rho<1$ and $C>0$, there is $m$ such that frequently in $i$, frequently in $N$, one has $|D_{miN}|>C\rho^m B_{miN}$.

The scale in the second test can depend on both parameters. The finite inequalities only use the named pair. The names belong to the original list for the candidate theory. They are held fixed across all scales. The tests and step may be selected anew for another $s$.

## 2. Order of limits

Write $a_m=r_m^{-2}s.S_2(n.\varphi,n.\bar\varphi;f_{r_m},g_{r_m})$. Time ordering survives every positive dilation. At each fixed $m$, [successive](SparseRunning/Selected.lean) gives the inner limit in $N$ for all sufficiently late $i$, then the outer limit in $i$. There is no assertion of a uniform cutoff index in $i$ or $m$.

[CommonBlock](SparseRunning/CommonBlock.lean) and [HighTests](SparseRunning/HighTests.lean) give an equivalence. Test 1 means there are starts $p(t)\to\infty$ with $a_{p(t)+j}\to0$ for every $j<k$. Test 2 means there is no bound $|a_m|\le C\rho^m$ for any fixed $C>0$, $0<\rho<1$. Strict upper and lower inequalities lift from the limits by openness, and finite intersections give the same indices throughout each block. In the reverse direction frequent inequalities yield closed inequalities after the two limits. Shrinking the tolerance, or enlarging the lower multiplier, absorbs equality. This proves [raw_iff](SparseRunning/Native.lean).

The proof from this test to [ProbeWitness](SparseRunning/Witness.lean) uses the existing short-distance frame for the length bound below. Conversely, separated words, the original name readings and the representation of a limiting functional identify the observed pair for any two representatives of the same two fields. This is [native_iff](SparseRunning/Names.lean). The equality is used on the limit, with no assertion that distinct representatives agree at finite cutoff.

An optional way to prove the test before making any choices of subsequences is [BeforeSelection](SparseRunning/Before.lean). It asks for the full 21-term upper test and uses eventual inequalities first in the period index and then in cutoff at a fixed period. Strictly increasing selections preserve them. The main proof does not assume this stronger condition.

## 3. A scalar recurrence from a radial equation

Suppose a complex finite-dimensional vector $F$ satisfies, for sufficiently small $r>0$,
$$
 rF'(r)=M F(r)+E(r),\qquad \|E(r)\|\le C r^\gamma,\quad \gamma>0 .
$$
For every positive log step, [sampling](SparseRunning/Radial.lean) gives $F(r_{m+1})=A F(r_m)+e_m$ with a constant map $A$ and a geometrically small error. This uses the original one-step estimate on a unit interval after the change $r=\exp(ht)$. Finitely many initial values enter the constant.

Let $a_m=\ell(F(r_m))$ and let $S$ shift a sequence forward by one. Cayley–Hamilton gives a monic polynomial $p$ of degree the dimension of the state space with $p(S)a$ geometrically small. Indeed, each fixed shift agrees with applying the corresponding power of $A$ up to a finite combination of shifted errors. The polynomial splits over $\mathbb C$.

One factor can be removed if $b_m=a_{m+1}-z a_m$ is bounded by $C\sigma^m$ in modulus and $a$ tends to zero on a subsequence.

* For $|z|<1$, forward iteration gives a geometric bound at any rate strictly between $\max(|z|,\sigma)$ and one.
* For $|z|\ge1$, iterate $|a_m|\le |a_{m+1}|+C\sigma^m$ **backwards** from indices of the vanishing subsequence. This gives $|a_m|\le C\sigma^m/(1-\sigma)$, including the unit circle.

If the starts witness $k$ vanishing entries, $(S-z)a$ has $k-1$ such entries at those same starts. Induction over the roots, counted with multiplicity, proves exponential decay whenever $k\ge\deg p$. This treats all Jordan blocks. The empty polynomial case already gives the bound. See [one_root](SparseRunning/Backwards.lean), [many_roots](SparseRunning/Blocks.lean), [component](SparseRunning/Linear.lean) and [excludes](SparseRunning/Probe.lean).

## 4. Why 21 entries suffice

The radial system produced by the trace identity acts on a table with $d^2$ entries. Its generator is $-(L+R)$, where $L,R$ apply the **same** one-leg matrix on the two indices. They commute and [share a monic annihilator](SparseRunning/Powers.lean) of degree $d$. Consider the operator space
$$
 U=\mathrm{span}\{L^aR^b+L^bR^a:0\le a\le b<d\}.
$$
The [dimension bound](SparseRunning/Triangle.lean) is $d(d+1)/2$. The identity belongs to this space, by the pair $(0,0)$ when $d>0$, and because the table space is zero otherwise. Right multiplication by $-(L+R)$ preserves $U$. In the interior, the two resulting pairs have one exponent incremented. At the boundary the common polynomial reduces both appearances of the power $d$ with the same coefficients. See [invariance](SparseRunning/Invariant.lean).

Compress $v$ to the functional $B\mapsto\ell(Bv)$ on $U$. The differential equation passes to the dual of right multiplication, the error is still power small by bounded linearity, and evaluation at the identity reads the original scalar. There is no symmetrization of the table or of the tested fields. [Compress](SparseRunning/Compress.lean), [Reduce](SparseRunning/Reduce.lean) and [Tensor](SparseRunning/Tensor.lean) implement this argument.

Finally, the [free-model contraction bound](SparseRunning/Weight.lean) at weight six only permits two minimal-weight letters. Three letters already exceed the weight. The two letters come from [four odd components](SparseRunning/Letters.lean), and [antisymmetry](SparseRunning/Pairs.lean) bounds their span by the six unordered distinct pairs. The selected short-distance frame injects `T.dim 6` into this space. Passing to the even subspace yields $d\le6$, hence $d(d+1)/2\le21$. [Dimension](SparseRunning/Dimension.lean) proves these inequalities for every admissible frame.

## 5. Where the hypothesis enters

Suppose the two anomaly terms $\bar r F$ and $r\bar F$ vanish together. Use the charge action and the trace identity to get zero stress trace. The [original linear dilation construction](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Dilation.lean) then furnishes a dilation operator $\Delta$ on the even fields of dimension at most three. Use the matrix of $\Delta-3$ in one basis on both indices. The normalized ordered two-point table obeys the equation in §3. The fixed outer stress insertion is separated from the two dilated supports at all sufficiently small positive radii, so the existing cluster estimate bounds the error by a positive power. The chosen entries of the two physical fields in that basis give a linear functional on the table. Its value is exactly the observed pair by multilinearity on separated words.

[exclusion_of_act](SparseRunning/Anomaly.lean) retains the original derivation of this equation, then uses the compressed recurrence. The small blocks force geometric decay, contradicting the second test. The [mirror equivalence](SparseRunning/Trace.lean) therefore excludes each cancellation separately. It gives both nonzero anomaly coefficients and both nonzero fields for the multiplet. The proof uses the established trace balance and current balance results. It does not assume a nilpotent part of order two or a real spectrum for $\Delta$.

[Charges](SparseRunning/Charges.lean), [Finish](SparseRunning/Finish.lean) and [Limit](SparseRunning/Limit.lean) splice this at the point where the two nonvanishing conclusions are required. [Existence](SparseRunning/Existence.lean) calls the earlier pressure selection and constructs the same target. [Final](SparseRunning/Final.lean) deduces the gap from that target. The proof does not recover the original logarithmic theorem or use the implication from the old input on the new path.

In the other direction the old logarithmic statement supplies, at $h=1$, a nonzero limit of $m^2 a_m$ for an ordered test pair. This forces $a_m\to0$ while every exponentially decaying sequence has $m^2a_m\to0$. [LogLimit](SparseRunning/LogLimit.lean), [original_pair](SparseRunning/OnePair.lean) and [Previous](SparseRunning/Previous.lean) turn this into the new input on the old hypotheses.

## 6. What the tests can and cannot detect

**Sharpness for the two-leg equation.** Choose the six diagonal entries $2^j\,2\pi i/65$, $0\le j<6$. At log step one the 21 unordered sums $2^j+2^k$ are distinct modulo 65. Their phases are 65th roots of unity. The [Vandermonde system](SparseRunning/Interpolation.lean) interpolates 20 initial zeros followed by one. Put the coefficients in one triangle of a table and sum all entries. This is a product readout, using the all-ones functional on each index. The [radial solution](SparseRunning/Waves.lean) satisfies the differential equation exactly, and the sampled values repeat every 65 steps. Thus the [20-term test](SparseRunning/Threshold.lean) is compatible with such an equation. This is a counterexample for the linear implication alone. Further field restrictions could reduce the required length.

**Separation of the scalar hypotheses.** A sequence equal to one at residue 21 modulo 22 and zero elsewhere passes the 21-term test but fails to converge to zero. Putting those same values on the diagonal $N=i$ alone produces an array passing the test on that diagonal while the successive limit is identically zero. [Controls](SparseRunning/Controls.lean) proves both assertions. Neither example claims a realization by an interacting gauge field.

## Sources and reuse

The scalar recurrence adapts the [matrix flow argument](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/MatrixFlow.lean). The dilation calculation and charge assembly specialize the original dilation file above and [the charge inputs](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Halves.lean). The proof retains the upstream [field and sector construction](../overlap_magnetic_vacuum_20261231/MagneticVacuum/) and [pressure selection](../overlap_pressure_ratio_20261231/PressureRatio/). The sources, prior contributors and manifests are listed in [the receipt](RECEIPT.md).
