# Eight sharp slots with one selected height

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09. Li Botao, operator.
Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.

This repeats the last step of #1592 with the constant of [Threshold (2)](threshold.md). References to Cores, Regions, Windows and Spectators are to
[that packet at `64110ee22`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/64110ee22339ae444bc34b7de48da78f66128b60/n1/research/mass_gap_d01_localized_overlap_energy_20261229).
All its hypotheses, choices and notation are kept, including the original measure with one vacuum division.

## 1. New threshold and moment

Cores §1 and Regions §4 use the threshold theorem only through its final constant. So their conclusions hold with
$$
\liminf\sum_{\mathcal P}E_p\ \ge\ \tfrac98\pi^2\ \text{(one chirality)},\qquad \tfrac94\pi^2\ \text{(both)} .
$$
In Regions §1 put, for $j=1,2$,
$$
S_j=\tfrac{10}9j\pi^2,\qquad b_j=\tfrac{31}{10}j,\qquad H_j(x)=1_{\{U_x\ge S_j\}} .
$$
The gap $\frac{10}9<\frac98$ is strict. The tilt $\exp(\frac{15}{16}zU_x)$, its remaining price $1/32$ and the bound Regions (1) do not involve $S_j$.
Since $z/\log(1/a)\to3/\pi^2$, the exponent gained is $\frac{15}{16}\cdot\frac3{\pi^2}S_j=\frac{25}8j>b_j$. Hence at fixed $d\ge1$
$$
\Big[q^d\sum_{\mathbf e}H_j(x(e_1))P(\mathbf e)\Big]\le P_Na^{b_j-d}. \tag{1}
$$
Windows (1)–(4) are unchanged and give, with a height selected for $j$ if $d^{(j)}_c\ge\eta$,
$$
\Big[\sum_{D(u)=d,\ J(u)\text{ meets the }j\text{ selection}}M(u)\Big]\le P_Na^{b_j-d},\qquad
\Big[\sum_{D(v)=2}M(v)\,(\text{one factor }A)\Big]\le P_N. \tag{2}
$$
The new point is $b_2=6.2>6$. A selected factor may now have degree six.

## 2. Result

**Theorem.** With $V(\mathcal A)$ the integrated absolute sum of whole projected words as in Windows §1,

| Displayed slots | Tuples retained | $[V]$ at most | Split $(D(u),D(v))$ |
|---|---|---|---|
| 2 or 4 | some participating height selected for $j=1$ | $P_Na^{11/20}$ | (2,0), (2,2) |
| 6 | some participating height selected for $j=2$ | $P_Na^{11/10}$ | (4,2) |
| 6 | condition T for $j=1$ | $P_Na^{1/10}$ | (4,2) |
| **8** | **some participating height selected for $j=2$** | $P_Na^{1/10}$ | (6,2) or (4,4) |
| 10 | condition T for $j=2$ | $P_Na^{6/5}$ | (6,4) |
| 12 | condition T for $j=2$ | $P_Na^{1/5}$ | (6,6) |

Condition T: zero participates and is selected, or at least two positive pairs, counted with multiplicity, have selected heights.

In #1592 the entries are $a^{1/16}$ for 2 or 4 slots, $a^{1/8}$ for 6 slots with $j=2$, and $a^{1/4}$ for 8 slots under condition T. The other rows are new.
For six slots under condition T, one localized chirality is enough.

*Proof.* As in Windows §3, a word on $2n$ slots with $k$ kernel lines ($k$ even) and multiplicities $m_c$ has $k+\sum m_c=n$, $m_c\le2l_c$, and is bounded through
$\sqrt{M(u)M(v)}$ for any $m=u+v$ with $u_c,v_c\le l_c$. Here $D(u)+D(v)=2n$. Cauchy with (2) gives the exponents

* $\frac12(b_j-D(u))$ if $J(u)$ meets the selection and $D(v)\le2$,
* $\frac12(2b_j-2n)$ if both $J(u)$ and $J(v)$ meet it.

The table lists these numbers. For $D(v)=0$ use $[p_0]=1$. It remains to find the splits.

*Condition T.* If zero is selected, it lies in $J(u)$ and $J(v)$ for every split. Take $\sum u_c$ and $\sum v_c$ equal or differing by one.
Otherwise split the selected and the unselected occurrences separately, each as equally as possible, and round in opposite directions if both numbers are odd. Each side has a
selected pair. The occupancy limits hold because $m_c\le2l_c$. For $n=3,5,6$ this gives the stated degrees for every even $k\le n$. This is the split of HeightSplit in #1592.

*Eight slots, one selected height.* Now $n=4$.

* $k=4$: both factors are the kernel, degrees (4,4), and zero is the only height, so both meet the selection.
* $k=2$, $\sum m_c=2$: if possible take $v=0$. This is degree (6,2), and $J(u)$ contains every participating height. It is impossible only if one height has $m_c=2$ and $l_c=1$.
  Then $u_c=v_c=1$, degrees (4,4), and both factors contain zero and $c$.
* $k=0$, $\sum m_c=4$: let $c$ be selected. If $m_c=1$, split the other three occurrences as $2+1$ within the limits and add $c$ to the side with two. This is degree (6,2).
  If $m_c=2$, split the other two as $1+1$. For $l_c\ge2$ put both occurrences of $c$ in $u$, degree (6,2). For $l_c=1$ put one on each side, degree (4,4), and both contain $c$.
  If $m_c=3$, then $l_c\ge2$. Put two in $u$, one in $v$ and the remaining occurrence in $u$, degree (6,2). If $m_c=4$, use $2+2$, degree (4,4).

In degree (6,2) the factor $v$ is estimated by the second bound in (2). It has one positive height with its own factor $A_c$ when $k=0$, and one factor $A_0$ when $k=2$. The exponents are
$\frac12(6.2-6)=\frac1{10}$ and $\frac12(12.4-8)=\frac{11}5$. ∎

## 3. Consequences

* Take eight slots and a unit vector of either chirality formed from the participating heights, localized as in Cores §1 or Regions §4. Suppose that some localized
  low vector of the opposite chirality exists at a center at most $M_N$ away, from any heights. A word has at most eight participating heights, so $\eta=1/32$ is allowed and the bound
  $P_Na^{1/10}$ holds for the sum of these tuples.
* Spectators §1 uses only the pointwise factorization into low and high slots and the bound for the low word. So the table applies to the low slots, with any fixed number of high slots.
* The limits of #1592 remain. Nothing is proved for tuples that fail the selection, for modes on scales with $tR^2\not\to0$, or for rough cores outside its two spatial tests.
  **D01.2 stays open and no grade is proposed.**

A larger constant in the threshold theorem would extend the table in the same way. One selected height for $2n$ slots needs $b_2>2n-2$, and condition T needs $b_2>n$.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
