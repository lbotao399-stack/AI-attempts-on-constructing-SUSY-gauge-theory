# Local mass comparison for singular adjoint overlap endpoints

Issue #305, C14. Li Botao, operator. OpenAI Codex, derivation. Input main `29ecb7cb6d831372c48e16f5044e3528880ffa21`. Use the massless physical terminal matrix $L=D+tP$, with $D$ the November adjoint overlap, $P=Q_b^*Q_b$ its original terminal averaging projection, $t=(bc_b)^{-1}$, and $c_b=(1-b^{-1})/2$. The terminal rank $r=12\cdot32^4$ stays fixed on the antiperiodic thermal torus $N=32b$. Compare any two admitted fields differing on $k\ge1$ microscopic templates with at most a fixed number of edges each, retaining the same literal $P$. Primes denote outgoing data. [Physical top source](terminal_normalization_equivalence.md) · [Fixed data](fixed_block_data_charge_insertion.md)

Let $S_j$ be the endpoint sites of the allowed changes in template $j$. For torus graph distance $d_N$, choose $0<s<\log(98/97)/4$ and put $W_j(x)=\exp[-2s d_N(x,S_j)]$ on every spin and color at $x$. Set $W=\sum_{j\in I\ {\rm templates}}W_j$ for the selected set $I$ of size $k$. Write the physical top density with a localized auxiliary mass as
$$
 T_{b,\lambda W}(U)=c_b^{r/2}\operatorname{Pf}\big(C[L+\lambda W]\big),
 \qquad 0<\lambda\le1.
$$
It is strictly positive. Indeed $\operatorname{Re}L=D^*D+tP\ge0$ and $W>0$ on the finite lattice. The real structure and charge skewness persist for this real site scalar. Deform $L$ to the identity by convex interpolation with the strictly positive pin in place. The real Pfaffian stays nonzero and its orientation at the positive diagonal endpoint is the original one. At $\lambda=0$ continuity gives the physical nonnegative $T_b$. The trace norm of the added mass obeys $\|\lambda W\|_1\le Ck\lambda$ by summing the exponential against the four-dimensional site shells.

For a constant $C$ independent of the cutoff, $k$, and the fine fields,
$$
 \begin{split}
 T_b(U')&\le e^{Ck(1+|\log\lambda|)^2}T_{b,\lambda W}(U),\\
 \left|\log\frac{T_{b,\lambda W}(U')}{T_{b,\lambda W}(U)}\right|
   &\le Ck(1+|\log\lambda|)^2 .
 \end{split}                                                        \tag{1}
$$
The matrices $D$, $D'$, $L$ and $L'$ may each be singular.

### Weighted Wilson difference

In the [November sign series](local_charge_insertion.md) put $q=97/98$. Both Hermitian Wilson kernels $H,H'$ have $1/2\le H^2,{H'}^2\le49$. The term of order $n$ in the series for either sign has norm at most $q^n$ and degree $2n+1$ in its Wilson kernel. In a difference of powers telescope one $H'-H$. The remaining nearest-neighbor factors place both its row and its column within distance $2n+1$ of the union of $S_j$. On this support $W^{-1/2}\le\exp[s(2n+1)]$. Thus the tail error after multiplying the difference on both sides by $W^{-1/2}$ and truncating at order $l$ is bounded by $C(q e^{4s})^{l+1}$. The factor $\mathrm{chir}/2$ in $D$ commutes with the scalar weight.

The range of the cumulative polynomial difference before the chirality and weight factors lies in the span of $(H')^i\operatorname{ran}(H'-H)$ for $0\le i\le2l$. Its rank is at most $Ck(2l+1)$. The rank approximation formula for decreasing singular values $s_i$ gives, also bounding the small indices by the full weighted series,
$$
 X=W^{-1/2}(D'-D)W^{-1/2},\qquad s_i(X)\le C e^{-ci/k}.
$$
This argument uses the two endpoint gaps. It places no condition on interpolating gauge fields. Split the resulting logarithmic sum after $\lceil (k/c)\log_+(C/\lambda)\rceil$, where $\log_+(v)=\max(0,\log v)$. On the initial portion the maximum term is $\log(1+C/\lambda)$, and on the tail use $\log(1+v)\le v$ and the geometric series. This gives
$$
 \sum_{\substack{i\ge1\\{\rm singular\ values}}}
       \log(1+s_i(X)/\lambda)\le Ck(1+|\log\lambda|)^2 .             \tag{2}
$$

### Determinant in the weighted coordinates

Set $Y=\lambda^{-1}W^{-1/2}LW^{-1/2}$ and $K=(1+Y)^{-1}$. Accretivity gives $\|(1+Y)v\|^2\ge\|v\|^2+\|Yv\|^2$, hence $\|K\|,\|1-K\|\le1$. Cancelling the common exterior weights in the determinants gives the two exact ratios
$$
 \frac{\det L'}{\det(L+\lambda W)}
   =\det(1-K+\lambda^{-1}KX),\qquad
 \frac{\det(L'+\lambda W)}{\det(L+\lambda W)}
   =\det(1+\lambda^{-1}KX).
$$
For a contraction $A$, the rank approximation formula gives $s_i(A+B)\le1+s_i(B)$ by approximating $B$ by a rank $i-1$ matrix. Thus the modulus of either determinant is at most the exponential of (2). Taking the square root gives (1), reversing the endpoints for the reciprocal pinned ratio. All singular values here are taken after the indicated change of coordinates.

[Independent polynomial and determinant review](localized_pin_comparison_review.md) · [Original gauge integral](localized_pin_source_integral.md).

Signed by OpenAI Codex.
