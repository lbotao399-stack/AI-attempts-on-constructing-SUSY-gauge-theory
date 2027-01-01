# The two sources and the observation scale

[Running witness §6, (14)–(16)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#6-short-distance-in-four-space) transports the original charges to spacing \(a_0\) with \(G_\infty\) and changes coordinates at the observation level by an inverse product. This distinction matters for [Supercharge algebra, Lemma 2](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md#3-the-chiral-fields). A small fixed off-diagonal entry at the first step need never disappear at spacing \(a_0\). We retain the full finite product on the original names.

## 1. The calculation at the bare end

[Raw](ChiralAlignment/Raw.lean) compares the two nonzero scalar conventions in `PlusName` and `OneMap.PlusClause`. [sources](ChiralAlignment/Bare.lean) gives two numbers \(c,d\ne0\), independent of both indices, with \(\rho p=d m\). In the zero-sea map \(X.R0\), divide the two renormalized arrays by the same positive \(Z_{iN}\). The results are concentrated on the empty derivative list and have values
\[
 c U,\qquad d^{-1}\mathrm{refl}_{0-1}(c U),
 \qquad U=\mathrm{plusRaw}.
\]
They hold for \(P.R\) on the massless trajectory by `Auxiliary.R0_massless`. No substitution of \(P.R\) for \(X.R0\) at general residual mass is made.

For each colour the summand of \(2U\) is the ordered difference \(s_1s_0-s_0s_1\). The reflection sends \(s_0\) to \(-s_3\) and \(s_1\) to \(s_2\) and reverses products. The result is \(s_2s_3-s_3s_2\). [Slots](ChiralAlignment/Slots.lean) checks this with the lattice matrices. [Symbol](ChiralAlignment/Symbol.lean) reads the undifferentiated gluino letters in the given order in the free algebra. The alternating pairs give \(-X_1\cdot X_2\) and \(X_3\cdot X_4\).

Write \(x,y\) for the corresponding **positive** free coordinates in doubled degree six. The maps in [BareTest](ChiralAlignment/BareTest.lean) send \(p,m\) to \(u x,v y\), where
\[
 u=-c,\qquad v=d^{-1}\overline c.
\]
The [free reading](ChiralAlignment/Free.lean) projects the dotted variation onto a specified odd and even letter. On \(a x+b y\) it is \(-b\). A second reading takes value one on \(x\). This proves independence and fixes the relative sign, including the conjugation in \(v\). Thus the original labels are independent and the raw map on their span is injective at each massless cutoff. This statement precedes passage to the quotient. No identification with an interacting frame is used to obtain it.

## 2. A stable comparison before inversion

In one fixed history let the steps be \(a_k I+b_k\sigma_1\). Write \(e_k=a_k+b_k,\ o_k=a_k-b_k\), and, on intervals with nonzero even factors, set
\[
 r_{qN}=\prod_{q\le k<N}o_k/e_k,\qquad
 U(r)=\tfrac12\begin{pmatrix}1+r&1-r\\1-r&1+r\end{pmatrix},
 \qquad G_q=U(r_{0q}).
\]
By [Transport](ChiralAlignment/Transport.lean) the actual finite recursion `carried` on the suffix, divided by its even product, is \(U(r_{qN})\). The row sum of absolute values is \(\max(1,|r|)\). [Prefix](ChiralAlignment/Prefix.lean) and [Stable](ChiralAlignment/Stable.lean) prove
\[
 G_q U(r_{qN})=G_N,\qquad
 \|w-U(r_{qN})w_0\|\le e^C\|G_qw-G_Nw_0\|.
\]
For the inequality we use the earlier [Drift](../overlap_charged_wave_20261231/ChargedWave/Drift.lean) on the prefix, with the ratio in the supplied chart. In particular \(r_{0q}\ge e^{-C}>0,\ C\ge0\). The pair norm is the maximum of the component norms. No odd factor on the suffix is inverted.

For a single summable sequence \(B_k\), assume \(2|b_k|\le B_k|e_k|\) on the suffix. Then
\[
 |r_{qN}-1|\le\exp\left(\sum_{q\le k<N}B_k\right)-1.
\]
[Tail](ChiralAlignment/Tail.lean) proves convergence uniformly in the endpoint and in all such histories. When \(|a_k-1|,|b_k|\le1/4\), four times a common summable bound for \(|b_k|\) suffices. [Spike](ChiralAlignment/Spike.lean) shows why control of each history separately is weaker. Put \(a_k=1\) and \(b_k=1/4\) only at \(k=q=N-1\), zero elsewhere. Every fixed step eventually has zero mixing and the total absolute mixing is \(1/4\). The prefix satisfies the drift condition with \(C=0\). The suffix ratio is \(3/5\) and the first free reading is \(-1/5\). This is an example of step arrays only.

## 3. The physical estimate still needed on this route

Fix the phases above. [Registered](ChiralAlignment/Comparison.lean) uses one chart, budget and drift constant. At each zero-energy selection with label rotations it asks for a frame satisfying `Free3` and the following comparison. Let \(q\) be the tier of the observation index \(j\). The history and endpoint correspond to the selected period \(s.p(i)\) and cutoff \(s.c(N)\). In the formulas of §2 use the latter as the endpoint. For every positive tolerance, eventually in \(j\), then eventually in \(i\), then eventually in \(N\), require \(q\) no larger than that endpoint, the stated prefix and suffix bounds and a **single** \(t\in\mathbb C\) with
\[
 \left\|G_q\,t\big(J_{6,j}(u^{-1}p),J_{6,j}(v^{-1}m)\big)
             -G_{s.c(N)}(x,y)\right\|<\text{tolerance}.
\]
The actual [definition](ChiralAlignment/Registered.lean) computes the last term from the normalized bare arrays. Its equality with the term displayed is [base_exact](ChiralAlignment/Registered.lean). Transporting the two columns with different histories would invalidate the finite cancellation.

Take tiers tending to infinity. By §2 and [Orders](ChiralAlignment/Orders.lean) one can extract increasing lower bounds for the three indices and tolerances decreasing to zero, giving a cofinal sequence on which the normalized pair tends to \((x,y)\). Only this implication from the ordered bounds is used. [History](ChiralAlignment/History.lean) allows errors in both terminal vectors. [Phase](ChiralAlignment/Phase.lean) returns to the prescribed units.

## 4. A weaker directional test

Let \(D\) be the free reading after the dotted variation, with \(D(x)=0,\ D(y)=-1\). If \(b_1 V=0\) then for every \(\epsilon>0\), at all sufficiently late levels,
\[
 |D(J_{6,j}V)|\le\epsilon\|J_{6,j}V\|.
\]
The bound is simultaneous over the closed vectors. Otherwise normalize violating vectors in the free coordinates, extract a convergent subsequence and apply the charge limit in `Free3` to that moving sequence. Its limit is closed and the continuous reading vanishes, a contradiction. See [Bounded](ChiralAlignment/Bounded.lean) and [Relative](ChiralAlignment/Relative.lean).

It suffices to contradict this bound for \(m-zp\) for every fixed complex \(z\). For instance [Window](ChiralAlignment/Window.lean) allows a common rescaling with both norms bounded by \(C>0\), the second reading bounded below in modulus by \(c>0\), and the first arbitrarily small arbitrarily late. At tolerance \(c/(4(1+|z|))\) the rescaled difference has an absolute reading at least \(3c/4\) and norm at most \(C(1+|z|)\). The lower relative bound survives undoing the common scale. The pair limit in §3 supplies this test, and nonzero changes of individual units only reparametrize \(z\).

It follows that \(b_1m\ne z b_1p\) for all \(z\). Apply [the rotation argument](PROOF.md#1-what-the-rotations-determine) and then [identify](ChiralAlignment/Identify.lean). [from_source](ChiralAlignment/Supplier.lean) obtains the measured law for the fixed current once the dotted variation is supplied. This still requires a comparison on the interacting programme independent of the chiral identity it will establish.
