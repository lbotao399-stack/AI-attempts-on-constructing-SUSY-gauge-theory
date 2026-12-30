# Quantitative spectral response on the actual links

Use CE (conditional_excess_counts, 93a114007a00833e22d218fd022e851dee9551d4)
with its fixed events, laws, pressure inputs and AC norm. Write $U_j(X)$
for the sum of the $j$th powers of the cut deficits of CE/defects (C2)
on field $X$. In particular $g_1=-E U_1$,
$2g_2=E(U_1^2-U_2)-(E U_1)^2$. All expectations below use the two
actual $P_t^T$ separately unless a coupling is specified.

## Width-three transport of these individual coefficients

For either $T$ take CE/pencil (P3)–(P5) on the opposite Weyl
space, with the same actual coisometry of A/uv20_exact_blocking
27–64 and Q/block (B1). Compute the hatted coefficients on $E_p$
with the law proportional on $T$ to
$\sqrt{\det F_p}\sqrt{\det\max(E_p,t^2 I)}\,d\mu_B$, complex
determinants. Keep all accidental zeros. The hard factor is inside
the fine-link integration. Uniformly on each event for fixed $p$,
$$
 \|g_j-\widehat g_j\|\le C_p V^{j+1}t^{4p},\qquad j=1,2 .       \tag{W1}
$$
This also holds conditional on any common positive-probability event in
the links. Indeed the two ordered lists, padding by ones, give
$\|d_i-\widehat d_i\|\le 2(t^2/\delta)^{2p}$ by (P4). The AC
difference equals the distance between the two cut endpoints by
nested derivatives. Each cut has norm at most one. Hence
$\|U_l-\widehat U_l\|\le C_p Vt^{4p}$ for $l=1,2$, and the
squared-sum error costs one additional $O(V)$ by submultiplicativity.
Normalized likelihoods differ from one by $O_p(V t^{4p})$ by (P5)
for $p\ge1$, also after conditioning on a common event. This proves
(W1). Take $p=2,3$ respectively to get $o(1)$ since $Vt^4=o(1)$.
One can instead keep the exact fine law and use $p=1,2$ respectively
for the observables alone. No gauge-space locality of the spectral
projector is implied.

## A directional perturbation bound

At any two admitted endpoints write $D_X,D_Y$ for the full
four-AP massless half-overlaps and $k_X,k_Y$ for the absolute
indices divided by two. Use the whole spin space for comparing
different index signs. For $f_x(u)=\min(x,(1-u^2/t^2)_+)$,
$$
 U_1(X)=\tfrac14\operatorname{Tr}_{\mathbb C} f_x(|D_X|)
                  - k_X x/2 .                                     \tag{W2}
$$
The $2k_X$ forced complex zeros account for the correction and
each extra quartet counts once. For $U_2$ square the test and
use $x^2$ in the correction. This follows from CE (C1).

Take $t<b<1$, $P=\mathbf1_{[0,b]}(|D_X|)$ and $R=1-P$. Allow
$D_Y-D_X=L+H$ with complex rank of $L$ at most $q$.
Assume $R(D_X+H)R$ on the high subspace has inverse norm at most
$G$ and define
$$
 Z_X=PHP-PHR[R(D_X+H)R]^{-1}RHP,\qquad
 B_X=q+\sum_i\min(1,2s_i(Z_X)/t).                                 \tag{W3}
$$
Here $s_i$ are complex singular values. On the empty high
space take the inverse term zero. The choices for the reversed
direction $B_Y$ may be different. Then
$$
 \|U_l(X)-U_l(Y)+(k_X-k_Y)x^l/2\|
             \le l(B_X+B_Y)/4 ,\qquad l=1,2.                      \tag{W4}
$$
This uses the AC norm over the entire interval. It can be
evaluated without dividing by a low eigenvalue.

To prove this, the derivative of the uncorrected trace for $l=1$
counts singular values below $t\sqrt{1-x}$ almost everywhere.
For $l=2$ multiply by $2x$. It suffices in each direction to
integrate the positive part of the count loss, for $l=1$.
A rank-$q$ change costs at most $q$ by min–max on its kernel.
As $D_X$ is normal, the output of $D_X+H$ on the graph
$v-[R(D_X+H)R]^{-1}RHPv$ for $Pv=v$ is $(PD_XP+Z_X)v$.
The graph norm dominates $\|v\|$. Thus through the tested
heights the count of $D_X+H$ is at least that of this Schur
matrix. The count of $D_X$ equals that of $PD_XP$ on $P$.
Split off the singular directions of $Z_X$ above $t/2$, paying
one each by rank. For the remaining perturbation $Z'$ the
sum of absolute shifts of ordered singular values is at most
$\|Z'\|_1$ by the trace-norm singular value inequality. For
instance apply rank-one Hermitian eigenvalue interlacing and
trace additivity successively to the spectral decomposition of
the perturbation of the Hermitian dilation, then divide by two.
Each ordered pair of response indicators differs on a set of
length at most $2|\Delta s|/t$ by the clipped squared test.
This proves (W4).

For arbitrary amplitude on $m$ links use PI/determinant (D3).
Choose $L$ by truncating the weighted difference there to
$q=O(m\log(C/b))$ terms so $\|H\|\le b/2$, giving $G=2/b$.
Alternatively with $L=0$, if $R D_Y R$ has small singular values,
lift the ones below $b/2$ to $b/2$ by SVD on $R$ and charge their
number as $q$ (include the opposite correction in $L$). In the
latter case $PHP,PHR,RHP$ are unchanged. This separates a
test on high resonances from singular values of a compressed
interaction with the occupied space. In either case
$$
 \|Z_X\|_1\le \|PHP\|_1+G\|PH\|_{\rm HS}\|HP\|_{\rm HS}.          \tag{W5}
$$
A coupling of the actual two laws with bounded mean of $B_X+B_Y$
would suffice for the first matching, including the known $x$
correction. This is conditional. If only part of a coupling is
covered, the omitted contribution is bounded by the expectation
of $U_1(X;1)+U_1(Y;1)$ there, where the final argument denotes
evaluation at $x=1$. In particular a missing mass $O(1/J)$
costs $O(1)$ under CE (C4) by its exponential tail above $J$.
No such nearly complete local surgery is inferred.

## An unconditional comparison inside fine link bins

Set $b=\sqrt t$ and $w=\beta^{4+1/100000}$.
Fix any $m$ links $S$, with arbitrary separation. Translate them
uniformly independently of $X$ and record the placement, or use
a fixed placement under translation invariance of $T$. Consider
**any** coupling of the same law $P_t^T$ with itself (conditional
on each placement) with identical exterior links and
$\max_{e\in S}\|X_e-Y_e\|\le\gamma\le c b$ in fundamental norm.
Then
$$
 E\|U_l(X)-U_l(Y)\|=o\left(\frac{m\gamma}{tw}\right),\qquad
 E\|U_l(X)-U_l(Y)\|^2=o\left(\frac{m^2\gamma^2}{t^2w}\right)
                 \quad(l=1,2).                                    \tag{W6}
$$
Constants are uniform over these couplings. This uses both
localized low legs in (W5), removing a full factor $w$ in mean
compared with a direct trace-norm Lipschitz estimate.

Indeed CE (C4) extends the low count estimate to $b$ under the
original law at $t$. Each line through $b$ gains at least
$(b_*/b)^2$ in the product ratio, with $\log(b_*/b)\asymp\log N$.
Thus $E\operatorname{Tr}P=o(V/w)$ including the forced zeros.
With $K_S$ the spatial weight of PI/determinant (D1), this gives
$$
 E\operatorname{Tr}(K_S^2P)=o(m/w)
$$
since the spatial sum of weights squared is $O(m)$ and the
translated projector density is uniform on average. Translation
moves the AP cuts by spin signs and the corrected representative
by link signs, as in F/sources 74–85.

For $H=D_Y-D_X$ we have
$\|K_S^{-1}H K_S^{-1}\|\le C\gamma$. In PI (D3)'s proof,
telescoping the order $n$ polynomial gives norm
$C\gamma(n+1)q_0^{\max(n-1,0)}$, $q_0=1023/1024$, since the
Wilson stencil changes in operator norm by $O(\gamma)$ independent
of $m$ and both endpoint contractions hold. The same support
through $2n+1$ steps gives the summable two-sided weights.
Hence $L=0$, $G=2/b$ for sufficiently small fixed $c$.
The two terms in (W5) are bounded respectively by
$C\gamma\operatorname{Tr}(K_S^2P)$ and
$C(\gamma^2/b)\operatorname{Tr}(K_S^2P)$ by Hilbert–Schmidt
factorization. Apply this also at $Y$, with $k_X=k_Y$ in (W4).
For the square use the deterministic trace bound $Cm$ times the
first estimate. No interpolation through admitted gauge fields
was used.

For instance record the exterior, placement and bins of diameter
$\gamma$ for the $m$ links. Use exact conditional simulation
twice independently given this information $H_0$ on each event
$T$. This retains all original gauge and hard factors in both
the bin probabilities and the conditional kernels. Then
$$
 E\|U_l-E[U_l\mid H_0]\|=o(1)
           \quad\text{if }m\gamma=O(t w).
$$
The two marginal laws here may have entirely different bin
probabilities. At $m\gamma=O(t\sqrt w)$ even the within-bin
variance in $g_2$ has vanishing AC norm in mean, since
$$
 \operatorname{Var}(U_1\mid H_0)
     =\tfrac12 E[(U_1(X)-U_1(Y))^2\mid H_0]
$$
and the AC norm is submultiplicative. The remaining variance is
that of the conditional mean. In particular comparing $g_2$
at this precision still requires matching this **between-bin**
variance and the mean of the exclusion term $U_2$. This
disintegration does not require that $H_0$ is a sparse observation
of CE/history. It confers no entropy control on the full exterior
and need not give common bins between index sectors.

## Conditional comparison with the pure gauge kernel

At $m\gamma=O(tw)$ the first estimate in (W6) still gives $o(1)$
if $Y$ is **any** admitted measurable representative in the same
bin and event as $X$, or a random such representative. Moreover,
write $G_{T,H_0}$ for normalized $\mathbf1_T d\mu_B$ conditional
on the bin information, and $P_{T,H_0}$ for the corresponding
clipped probability. On each branch separately,
$$
 E_{H_0\sim P_t^T}\,\|P_{T,H_0}-G_{T,H_0}\|_{\rm TV}=o(1).         \tag{W7}
$$
The expectation retains the actual clipped **bin** masses. This
does not license dropping any determinant from those masses or
using total variation alone on observables of growing size.

Indeed with $P_Y=\mathbf1_{[0,b]}(|D_Y|)$ and
$R_X=\mathbf1_{(2b,1]}(|D_X|)$,
$$
 2b\|R_XP_Y\|\le \|D_XR_XP_Y\|
            \le b\|R_XP_Y\|+C\gamma .
$$
Commute the projectors with their own normal operators on the
appropriate side. Therefore
$$
 \operatorname{Tr}(K_S^2P_Y)\le
 2\operatorname{Tr}(K_S^2(1-R_X))+C m\gamma^2/b^2 .
$$
The double-height count at $X$ still satisfies (C4)'s estimate,
and $w\gamma^2/b^2=o(1)$. This recovers the same mean low
trace bound in both directions without a law hypothesis on $Y$.

To compare the actual clipped weights use the identity
$$
 \log C(t)=\log C(b)-
      \tfrac12\int_t^b\operatorname{Tr}_{\mathbb C}
                        \mathbf1_{[0,u]}(|D|)\,du/u .
$$
The baseline difference costs $O(m\gamma/b)$ by the
$1/b$-Lipschitz bound on clipped log and the weighted estimate
$\|H\|_1\le C m\gamma$. For the integral repeat the graph
argument of (W4) with $q=0$, keeping $Z_X$ whole. Each changed
indicator costs at most $|\Delta s|/t$ in this metric.
Consequently
$$
 E|\log C_X(t)-\log C_Y(t)|
   \le C m\gamma/b+o(m\gamma/(tw))=o(1).
$$
Take $Y$ independently conditional on $H_0$ from $G_{T,H_0}$.
The conditional tilt density is $C(t)/G_{T,H_0}[C(t)]$.
Thus the total variation distance in (W7), using the supremum
over events convention, is the conditional tilted mean of
$(1-G_{T,H_0}[C(t)]/C_X(t))_+$. Convexity bounds it above by the
conditional mean of $(1-C_Y(t)/C_X(t))_+$, itself bounded in mean
by the log difference just estimated. The same-event condition
allows the branch power to cancel, even in odd classes.
