# Independent sharp slots from one site trace and one unfiltered row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

## 1. Statement

Use [Crossed §§1–2](crossed.md) and
[Original windows §§1–3](../mass_gap_d01_localized_overlap_energy_20261229/windows.md).
Write $W(\mathbf c)$ for the original whole centered coefficient
on $2n$ chiral rows $r_i E_{c_i}$ at the **entire** actual heights
$c_i$. Count every slot, including spectators. Take any fixed
$n\ge3$, $2n\le M$, and choose
$0<\epsilon\le\min(10^{-9},1/(1024(M+1)))$ before the plateau
choices of [Windows §1](windows.md). A participating height is
selected at level $j\ge1$ if $h_c(H_j)\ge\lambda_N$ for
$0<\lambda_N\le1$, $\lambda_N^{-1}\le P_N$. At level zero all
participating heights are selected.

A nonzero word uses exactly $2k$ kernel slots and $m_c$ slots
in each chirality at every $0<c<1$, where
$$
          k+\sum_{c>0}m_c=n,\qquad m_c\le2l_c .
$$
This follows by the compulsory kernel top and the mixed
determinants **before** taking absolute values. Height one does
not contract in the centered word. Test the tuple as follows.

* Split $m_c=u_c+v_c$ with $|u_c-v_c|\le1$ at every height
  and $D(u)=2\lceil n/2\rceil$, $D(v)=2\lfloor n/2\rfloor$.
  Each part fits $l_c$. Such splits always exist by distributing
  the odd remainders, since $k$ is even.
* On each side choose one height in $J(u)$ or $J(v)$, respectively,
  selected at a level $j_u$ or $j_v$ between zero and $n-2$.
  A side of degree two can use only level zero. The same height
  may be used on both sides if it belongs to both sets.
* Retain the tuple if some such choices give $j_u+j_v\ge n-2$.

Then
$$
          \boxed{\quad
             \left[\sum_{\mathbf c\ {\rm retained}}
                        |W(\mathbf c)|\right]\le P_N a^{1/256}.
                 \quad}                                           \tag{1}
$$
The selection and split can vary with the draw and the tuple.
This controls arbitrary independent masks or a joint multiplier
of modulus at most one, followed by any grouping into disjoint
bins. It applies to absolute size, hence also to replacement error
on the same tuples. In particular it does not need a marked $F$
to be among the occupied slots.

* For **six slots** one participating height selected at level
  **one** suffices. With $k=2$ the first side contains zero and
  the unique positive occurrence. With $k=0$ the selected height
  is either already on both sides or can receive a singleton in
  the larger side, including when the other two occurrences agree.
* For **eight slots** one level-two height suffices. Alternatively
  a level-one kernel height or at least two level-one positive
  occurrences suffice. Count a positive height $m_c$ times.
  For $m_c\ge2$ it occurs on both sides. Otherwise distribute
  the needed singletons first, then the rest evenly. With $k=4$
  there are only the two copies of the kernel.
* A six-slot sufficient spatial test is the single-vector test
  of [Windows §2](windows.md), using just the participating
  heights. There is no demand for mass concentrated on both
  signs, for a particular measured row to detect a prescribed
  native line, or for an upper bound on the rest of the inverse.
  This extends the range of the
  [earlier observed-line argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/12d02eb6ca24c25a4b78b8b5fad3019b2b5403b4/n1/research/overlap_d01_actual_mesoscopic_joint_observed_sources139_146_dec29/d01-actual-one-core-opposite-observed-split-probe-six-slot-dec30.md)
  for this test, with a different exponent.

## 2. The determinant weight which pays for the second omission

On each draw take the finite roster $x_i=r_i/\sqrt q$ in
Crossed. The sum defining $A_c$ includes all these rows,
regardless of the heights assigned to them in a particular
tuple. Put
$$
               V(u,v)= U(u)\prod_{c>0} A_c^{v_c}.
$$
We claim
$$
       |W(\mathbf c)|\le C_n
          \sqrt{ M(u)V(u,v)\,M(v)V(v,u) }.                          \tag{2}
$$

For the kernel, take a line attaining the maximum in $B_0$.
In the alternating top on the $2k$ normalized rows expand along
this line and its orthogonal complement in the kernel.
The line has complex dimension two and its complement has
dimension $2k-2$. Thus exactly two slots must come from the
line and $2k-2$ from the complement. Hadamard gives a bound
$C_n A_0 B_0^{k-1}\le C_n A_0^{k-1}B_0$ since $k\ge2$
when the kernel participates. This accounts for $K_0$.

At a used positive height abbreviate $m=m_c$ and put
$\ell=\mathbf1_{\{u_c\ge2\}}+\mathbf1_{\{v_c\ge2\}}$.
Then $\ell\le\max(0,m-2)$ by the balanced split. On a sign
$\sigma$ and a line attaining the minimum in $B_c$, expand
the exterior product of its $m$ normalized rows into line and
complement. At most two can use that line. Hence for $\ell>0$
at least $\ell$ rows come from the complement. By Hadamard,
the squared exterior norm on this sign is at most
$C_n A_{c,\sigma}^{m-\ell}B_c^\ell$.
The other sign costs $A_{c,-\sigma}^m$. The mixed pairing
apart from its scalar is unitary. Thus the squared determinant
at this height apart from that scalar is at most
$$
        C_n A_{c,\sigma}^{m-\ell} A_{c,-\sigma}^{m} B_c^\ell
           \le C_n A_c^m X_c^{m-\ell} B_c^\ell .
$$
Indeed extract $(A_{c,+} A_{c,-})^{m-\ell}$ and use
$A_{c,+} A_{c,-}\le A_c X_c$. This also proves the estimate
for $\ell=0$, without using an omitted line. The remaining
scalar is $p_* q^k\prod_c s_c^{m_c}=\sqrt{M(u)M(v)}$.
This proves (2), even if some of the weights vanish. Bounding
every projected row separately by its norm would lose the
$B_c$ needed in Crossed §3 when the mate must be excluded.

## 3. Sum without a spectral counting factor

For each retained tuple use one admissible split and levels.
There are only boundedly many level choices at fixed order.
All selections can be made by a finite order rule. Apply
Cauchy–Schwarz in the joint sum over tuples and the original
positive integration. One factor before the square root is
$$
                 \left[\sum_{\mathbf c}
                            M(u)V(u,v)\right] .                    \tag{3}
$$
For each fixed $u$ the sum of $\prod_c A_c^{v_c}$ over
corresponding tuples is bounded by $P_N$. Indeed designate the
kernel positions, match equal-height positive positions between
signs and label each such pair by its part. These discrete
choices cost a constant depending only on $n$. Permuting the
fixed multiset $u$ among its pair positions has bounded cost.
Letting the remaining pair labels vary freely gives at most
$(1+\sum_c A_c)^n$. This only overcounts the nonnegative
weights after the determinant estimate. The operation introduces
no factor in the number of possible heights.

For $d=D(u)\ge4$ the chosen charge gives
$\sum_{c\in J(u)}h_c(H_{j_u})\ge\lambda_N$, also at level zero.
Thus by [Crossed (1)–(2)](crossed.md), (3) costs at most
$$
                    P_N\,a^{b_0j_u-(d-2)-2\epsilon d}.
$$
At degree two use [Original windows (3)](../mass_gap_d01_localized_overlap_energy_20261229/windows.md)
directly. Here $U(u)\le A_c$ for a single positive occurrence
and $U(u)\le P_N A_0$ for the pure $k=2$ kernel. This gives
$P_N$, sufficient since $j_u=0$. The other side is identical.
Using $D(u)+D(v)=2n$, the power after taking the square root
is at least
$$
         \frac{(b_0-2)(n-2)-4\epsilon n}{2}
                    \ \ge\ 1/256 .
$$
This proves (1) on all rank strata with the original single
division. When the same event is paid twice the two factors
still come from one application of Cauchy on that measure.

## 4. Restoring other slots

As in [Spectators §1](../mass_gap_d01_localized_overlap_energy_20261229/spectators.md),
(1) can count only the slots below a threshold $c_0>0$ with
$q/c_0\le P_N$. Take the entire low subword, apply its own test
and allow any fixed number of additional high slots with
independent masks. High mixed determinants cost a polynomial
after the absolute height sum. The unique kernel top and $p_*$
stay in the low word. Original contact terms are expanded
first as in Original windows §5. A slot removed in a contact
cannot be used to pass the test. All the constants are at fixed
degree, period, output and plateau as in Windows.

The result leaves tuples with insufficient charged heights
uncontrolled by this argument. In particular the spatial test
on one vector is sufficient, and no assertion is made that every
participating subspace satisfies it. No grade change follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
