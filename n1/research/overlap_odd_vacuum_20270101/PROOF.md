# Odd vacuum derivatives and ordered insertions

## 1. The same finite integral

Fix the original finite regulator $r$ with side $n$, coupling $\beta$, raw link measure $dU$, gauge density $g$ including the cutoff, and zero-mass divisor $Z(0)$. Write

$$
 P_U(z)=\sum a_i(U)z^i,\qquad
 Z(z)=\int P_U(z)\,dU,\qquad
 s_i=\left|[z^i]\bigl(Z(z)/Z(0)\bigr)\right|.
$$

Here $P_U$ is [the sea density polynomial](../mass_gap_u05_vacuum_disk_20261230/). Its coefficients are nonnegative on an even box. Thus $\int a_i=|[z^i]Z|$. The original positive divisor is used throughout. No division by $P_U(0)$ occurs. In particular zero modes of the individual field stay in the calculation.

For an insertion $A$ in the raw free algebra let $D_U(A)$ be the original zero-mass Berezin evaluation **after ordering**, times $g(U)$. Set $E_U(A)=D_U(A)$ on $4\nmid\nu(U)$ and zero elsewhere, where $\nu$ is the original index. Write $E(A)=\int E_U(A)\,dU/Z(0)$, called `bad` in [OrderedIndex](../overlap_ordered_index_20270101/). The total absolute coefficient sum $T(A)$ is computed **before ordering**. Membership in `room n d` bounds the number of raw fermion letters by $\lfloor d/3\rfloor$. The twist acts before ordering. This order matters even when one works with the full centered observable.

## 2. What the scalar detects

Let $m$ be the complex nullity. On $g\ne0$ the charge obstruction is exactly $m\equiv2\pmod4$. [Rank](OddVacuum/Rank.lean) and [Null](OddVacuum/Null.lean) identify the count in the augmented Fock space computation with the one in the polynomial factorization. The first nonzero mass degree is $m/2$, and later nonzero terms have that parity. With $K=12n^4/199$, on an even box of side at least four the original [coefficient inequality](../mass_gap_u05_vacuum_disk_20261230/CoefficientFloor.lean) gives

$$
 (K-i)a_i(U)\le(i+2)a_{i+2}(U).
$$

If $j$ is odd and $j\le K$, positivity propagates in steps of two to $j$. Consequently [local_support](OddVacuum/Support.lean) gives

$$
 a_j(U)>0\quad\Longleftrightarrow\quad
 g(U)\ne0,\quad m(U)\le 2j,\quad 4\nmid\nu(U).
$$

The same support statement holds for the unnormalized weight of the $j$th derivative. The [zero test](OddVacuum/Readout.lean) uses the sea theorem on pointwise vanishing of a nonnegative coefficient with zero integral. This is what permits a statement about **every** active field in addition to the almost-everywhere statement. For $d\ge6$ take $j=2\lfloor(d-6)/12\rfloor+1$, the last odd integer with $6j\le d$. Then $m\le 2j$ on the exceptional parity is exactly $3m\le d$. By [Dimension](OddVacuum/Dimension.lean), if $j\le K$, a nonzero global derivative is equivalent to the existence of an active field and an ordered test of dimension at most $d$ whose value changes under the twist. Below six this change cannot occur. Detection is in the ambient filtration. A prescribed physical list can have a smaller span.

The derivative itself has a fixed insertion. Write $B=\frac12\sum_x\iota_x C_x$ with $C_x$ the charge row and $x$ ranging over site, spin and colour. [FixedProbe](OddVacuum/FixedProbe.lean) proves
$E(B^j)=\mathrm{globalMoment}_j=j![z^j]\bigl(Z(z)/Z(0)\bigr)$ for odd $j$. The operator $B^j$ is formed before ordering. The mate in every charge row is at the same site and colour, with spin permutation $(1,0,3,2)$ and phases $(-1,1,1,-1)$ in zero-based order. A literal word of $j$ consecutive mate pairs has twist $-1$. The signed exceptional reading of such a word equals its entire normalized reading by [the finite difference identity](../overlap_ordered_index_20270101/PROOF.md).

Expand $B^j$ and maximize **after applying the integrated functional**. At most $(12n^4)^j$ ordered lists occur with absolute scalar weight $2^{-j}$ each. There is one list $x$ of length $j$, fixed independently of $U$, such that

$$
 j!s_j\le(6n^4)^j|E(W_x)|.
$$

This proves [literal](OddVacuum/Literal.lean) and [witness](OddVacuum/Witness.lean). The list can vary with the regulator. The lower estimate uses neither a continuity claim for the maximizing list nor a maximum inside an integral.

## 3. The pointwise upper estimate

Assume $2j+2\le K$, the condition `Slack n j`. First consider a field on which $a_j>0$ and $j=2r+1$. The original polynomial has the conjugate root pairing on the imaginary axis. Removing factors $X$ and $X^2+t$ with $t\ge0$ gives, by induction,

$$
 a_i a_{k+2}\le a_{i+2}a_k\qquad
 (i\le k,\ i\equiv k\bmod 2).
$$

Here is the step for the quadratic factor. Put $b_i=a_{i-2}+t a_i$ with negative indices zero. The constant and quadratic terms of $b_{i+2}b_k-b_i b_{k+2}$ have the asserted sign by the shifted and unshifted inequalities. In its linear term the two $a_i a_k$ cancel. For $i+2\le k$, the remaining comparison is
$a_{i-2}a_{k+2}\le a_i a_k\le a_{i+2}a_{k-2}$.
For $i=k$ the difference is zero. This proof works across vanishing coefficients. See [Stride](OddVacuum/Stride.lean), [Quadratic](OddVacuum/Quadratic.lean) and [Axis](OddVacuum/Axis.lean).

Choose a positive number $u$ with $u^2=a_j/(2a_{j+2})$. The capacity bound gives $u\le1$. The tilted terms $b_i=a_i u^i$ obey the same inequalities and $b_j=2b_{j+2}$. On the odd progression each preceding term is at most twice its successor up to $j$, and each following term is at most half its predecessor from $j$ onwards. The lower part costs at most $(2^{r+1}-2)b_j$, and the part starting at $j$ at most $2b_j$. The even terms vanish. Therefore

$$
 P_U(u)\le2^{r+1}a_j u^j.
$$

For $j=2r$ on the complementary parity apply the odd calculation to $XP_U$ and cancel $u$. See [Geometric](OddVacuum/Geometric.lean), [Evaluate](OddVacuum/Evaluate.lean) and [EvenPrice](OddVacuum/EvenPrice.lean). All comparisons are pointwise. The chosen mass disappears before integration.

Now take $d\le6j$. The original [boundary word estimate](../mass_gap_u05_boundary_words_20261230/) and the length bound in [Carrier](OddVacuum/Carrier.lean) give

$$
 |D_U(A)|\le P_U(u)\,\mathrm{weighted}_u(\mathrm{order}(A)),\qquad
 u^j\,\mathrm{weighted}_u(\mathrm{order}(A))\le(2j)!\,T(A).
$$

On the exceptional sector the only case requiring the estimate has $g\ne0$ and $m\le2j$, hence $a_j>0$ for odd $j$. In all other cases the exceptional value vanishes. This proves [pointwise](OddVacuum/Bound.lean) with
$C_j=2^{\lfloor j/2\rfloor+1}(2j)!$,

$$
 |E_U(A)|\le C_j T(A)\,a_j(U).
$$

On the complement the corresponding even estimate bounds $D_U-E_U$. For a `Good` insertion (a finite sum of words with continuous coefficient functions) with $T(A(U))\le B$ uniformly, [Average](OddVacuum/Average.lean) gives $|E(A)|\le B C_j s_j$. With the additional room $2(j+1)+2\le K$, the two disjoint contributions give [joint](OddVacuum/TwoOrders.lean),

$$
 \left|\int D_U(A(U))\,dU/Z(0)\right|
 \le B(C_j s_j+C_{j+1}s_{j+1}).
$$

Neither the tilt nor the log-concavity comparison is applied to the gauge average.

## 4. Limit statements

Fix the period index $i$ before taking the cutoff $N$ to infinity. For fixed $j$ the size and capacity restrictions eventually hold. A nonnegative sequence is `Swift` precisely when multiplication by any fixed nonnegative integral power of inverse spacing still gives limit zero. At fixed $i$ the factor $(6n^4)^j$ grows at most polynomially. The two estimates above show that for odd $j$, $s_j$ is `Swift` if and only if all `Good` insertions in `room n (6*j)` with $T\le1$ have uniformly rapid exceptional readings. The universal test quantifier is **inside** the eventual cutoff bound. See [Tests](OddVacuum/Tests.lean), [Rates](OddVacuum/Rates.lean) and [Uniform](OddVacuum/Uniform.lean).

There are two applications to the signed input of [#2789](../overlap_ordered_index_20270101/).

* [Orders](OddVacuum/Orders.lean) proves that for each fixed odd order, eventual exact vanishing at every sufficiently late period is equivalent to eventual escape from every bounded exceptional nullity window. With late matching this suffices for the signed input.
* [Cutoff](OddVacuum/Cutoff.lean) and [Source](OddVacuum/Source.lean) use rapid decay instead of exact vanishing. For each odd order require rapid decay at every sufficiently late period. For each tested word require polynomial growth of the absolute raw coefficient sum of the actual corrected observable, including the terms from centering. Late matching then gives `Relative o G`. The period threshold can depend on the order or the word, and the growth constant and power can depend on the period. Both selection maps retain their original order.

These are sufficient inputs for the fitted programme. The converse for unit tests ranges over a larger class and supplies no necessity claim for a particular fitted family. Establishing the actual interacting scalar bounds remains a separate problem.
