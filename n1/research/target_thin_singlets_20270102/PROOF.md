# From the measured singlet to the pair diagonals

Fix the array and write \(d=p_m>0\), \(N=K(m,n)\), \(a=d/N\), \(L=6N^4\). Brackets below apply the original complex linear functional `TargetCenteredSusceptibility.read` at \(N,\beta_{mn},c\). At a fixed cutoff every finite identity uses this one functional. In particular there is no product of separately normalized expectations.

## 1. The actual repeated word

Write \(B_{x,v}\) for the two original bilinears, including their scalar shifts. Put
\[
 T_x=\tfrac12\sum_v B_{x,v},\qquad T=\sum_x T_x,\qquad R=\mathrm{bareAddMark}_N .
\]
In the algebra, \(T=R-L1\) by [offset](TargetThinSinglets/Marks.lean). This uses the original charge pairing and the number of pairs, not the dimension of the spinor space. The recovered direction in the [statement](README.md) is an actual linear combination of the two fitted labels. For a single occurrence, the two wrapped parts combine by the parity identity of the bare array. The allowed bilinear block gives the row \(\sum_v Z_{uv}B_{x,v}\). Summing the rows with weights \(r_{n,u}/2\) therefore gives \(T_x\). The chosen compact test has periodization one. In particular, after summing over sites one gets \(a^4 T\) at every gauge field, with no dependence on the auxiliary presentation.
[Slot](TargetThinSinglets/Slot.lean) and [Reading](TargetThinSinglets/Reading.lean) give
\[
 S_j(n)=a^{4j} M_j,\qquad M_j=\langle T^j\rangle. \tag{1}
\]
This is a power **inside** the expectation. There is no exchange of Grassmann factors. Recovery is required eventually, so (1) holds simultaneously at every order on that same tail. No determinant lower bound on the fitting matrix is used.

## 2. Why an upper estimate on a real part suffices

Denote by \(A_i\) and \(C_i\) the normalized additive and centered mass coefficients at this cutoff. For \(j\le L\), the original [change of mass variable](../target_bilinear_contacts_20270101/TargetBilinearContacts/Triangle.lean) and [Taylor identity](TargetThinSinglets/Taylor.lean) give
\[
 A_j=\sum_{i=0}^j {L-i\choose j-i} C_i,\qquad
 j! A_j=\langle R^j\rangle. \tag{2}
\]
The first identity is obtained by using \((1+t)^L\) and the variable \(t/(1+t)\). The second takes the factorial outside the integral of the actual additive insertion. It uses the original Wilson factor and the same nonzero vacuum. The \(C_i\) are nonnegative real by the [positive occupation expansion](../target_occupation_coefficients_20270101/README.md). In particular
\[
 |C_j|\le\operatorname{Re}\langle R^j\rangle
 =\sum_{i=0}^j {j\choose i} L^{j-i}\operatorname{Re}M_i . \tag{3}
\]
The coefficient of \(C_j\) in \(A_j\) is exactly one. For the equality in (3) use \(R=T+L1\). The scalar term commutes with \(T\). All multipliers on the last line are nonnegative real. Neither signs of the individual \(\operatorname{Re} M_i\) nor bounds on imaginary parts enter the inequality. See [restored](TargetThinSinglets/Moments.lean) and [visible](TargetThinSinglets/Reverse.lean).

For fixed \(j\), \(L\ge j\) eventually. Powers of \(N\), \(L\), the binomial coefficients in (2) and both \(a^{4j}\) and \(a^{-4j}\) are slow. Fixed finite sums and products preserve slow growth. Thus upper estimates in (1) through order \(j\) give slow \(C_i\) through \(j\) by (3). Conversely (2) and the binomial expansion of \(T^i=(R-L1)^i\) bound the **norms** of the readings through \(j\). This proves [finite_test](TargetThinSinglets/SameGrid.lean). The [fixed-order criterion](../target_thin_orders_20270102/TargetThinOrders/Criterion.lean) now gives the equivalence with absolute centered prices. For lists through length \(q\), readings through \(\lfloor q/2\rfloor+1\) suffice. The number of required orders is independent of \(N\).

The argument through this point uses no boundedness of separated words. Under the local span and observation assumptions of [full_comparison](TargetThinSinglets/Application.lean), applying the [preceding array comparison](../target_thin_orders_20270102/TargetThinOrders/Application.lean) to the recovered coefficients gives both conclusions with the same array and the same subsequence. The comparison tests boundedness and convergence separately.

## 3. Removing the separated tuples

For fixed \(h>0\) use the original finite patches \(t\in I_{d,h}\), with periodized weights \(\lambda_t(y)\). These are nonnegative and sum to one at every \(y\), including the seam. For a patch and a column label \(u\), the insertion is
\[
 F_{t,u}=a^4\sum_x\lambda_t(\operatorname{position}_a x)
                      \sum_v Z_{uv}B_{x,v}.
\]
Here [patched_read](TargetThinSinglets/Packets.lean) uses the two wrapped components of each actual label. In particular each \(F_{t,u}\) is constant in the gauge field. By [patch_sum](TargetThinSinglets/Deposit.lean), \(\sum_{t,u}(r_{n,u}/2)F_{t,u}=a^4T\). Expanding the ordered product gives
\[
 S_j=\sum_{\boldsymbol t,\boldsymbol u}
    \left(\prod_{s=1}^j (r_{n,u_s}/2)\right)
    \left\langle F_{t_1,u_1}\cdots F_{t_j,u_j}\right\rangle. \tag{4}
\]
Each factor in the scalar product is \(r_{n,u_s}/2\). The [product expansion](TargetThinSinglets/Ordered.lean) uses a head and tail of the index function, with the head inserted on the left. No multinomial coefficient is used.

Call a tuple clear if every ordered pair of positions \(s<l\) has patch centers at periodic distance at least \(7h\). The [two-site estimate](../target_bilinear_contacts_20270101/TargetBilinearContacts/Pairs.lean) gives separation at least \(h\) of the corresponding patch supports. This supplies the full list predicate `Separate`. At fixed \(j,d,h\), all the words in this part of (4) are fixed as \(n\) varies. Only the outside scalar weights can move. If \(X\) is bounded on separated words, and both components of \(r_n\) are slow, [slow_far](TargetThinSinglets/Separated.lean) therefore bounds this entire part in norm by a slow sequence.

Let \(E_j\) be the sum of the other terms in (4). Adding or subtracting the clear part preserves the existence of a slow upper estimate for a real part. For \(j=0,1\) all tuples are clear, so \(E_j=0\). The argument uses no bound on the individual summands of \(E_j\). In particular it preserves cancellations between different label assignments.

## 4. Eliminating the fitted coefficients

For positions \(y=(y_i)_{i=1}^j\), put
\[
 C_{d,h}(y)=\sum_{\boldsymbol t\ \text{not clear}}\prod_{i=1}^j\lambda_{t_i}(y_i).
\]
Nonnegativity and unit total weight over all tuples give \(0\le C_{d,h}\le1\). A clear tuple with nonzero product requires every pair of positions to have distance at least \(h\), by `support_far`. For a tuple in the displayed sum some center pair has distance below \(7h\). A nonzero product then forces the corresponding positions to have periodic distance below \(13h\), by `support_close`. This proves [both boundary assertions](TargetThinSinglets/Support.lean), with strict inequalities on the open neighborhoods.

For each fixed tuple of patches, sum over the column labels in (4) before integrating. The exclusion test depends on the patches alone. By [local_patch](TargetThinSinglets/Local.lean) each index independently restores \(a^4\sum_x\lambda_{t_i}(\operatorname{position}_a x)T_x\). [Weave](TargetThinSinglets/Weave.lean) makes the bijection of index functions explicit. Expanding into ordered site tuples and interchanging two finite sums now yields
\[
 E_j=a^{4j}\left\langle\sum_{x_1,\ldots,x_j}
 C_{d,h}(\operatorname{position}_a x_1,\ldots,\operatorname{position}_a x_j)
 T_{x_1}\cdots T_{x_j}\right\rangle. \tag{5}
\]
See [remainder_read](TargetThinSinglets/Tuples.lean) and [reassemble](TargetThinSinglets/Coordinates.lean). Real parts are taken after the full sum. The density in (5) is independent of the recovery weights.

## 5. Quantifiers on the width

At each order \(j\), an upper estimate for (5) at any one fixed \(h_j>0\) gives an upper estimate for (1) at that order. The latter is independent of \(h\) and hence gives the estimate at every other fixed width. To apply (3) through \(k\), take the common tail of the finitely many estimates through \(k\). Taking all fixed \(k\) proves [one_array](TargetThinSinglets/Radii.lean) after choosing a realization using the original presentation theorem. No common tail over unbounded orders is asserted. The constants used to remove the clear terms can depend on \(h_j\). In particular, this argument gives no moving-width test by itself.

Construction research for #1639 and #305. Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra and Gemini Neon research cross-checks on public inputs. No change to scores or physical targets.
