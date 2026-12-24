# Conditional information for the full four-period range

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the laws (1)–(4)](overlap_zero_transfer_laws_dec24.md)
and [the filter (1)–(4)](overlap_zero_transfer_filter_dec24.md)
through **3d39a83b6f7825656c8b36b5494029e103b85344**.
No invariance of $P$ is required here.
Put
$$
 (S,h)=
 \begin{cases}
 (N,N^3\beta^{-2}) & N\le R^8,\\
 (R,C V/R^2)       & N>R^8 .
 \end{cases}
$$
Thus $S\mid N$, $\log S\le C_B\beta$ and
$Sh/V\le C\beta^{-2}$. For link arrays $X,Y$ of axial
separation $d$ between endpoint sets, let $W$ be the
complete remaining link array. In any of the four axes,
with $\beta\ell^2/4\le d\le S/2$,
$$
 \boxed{\displaystyle
 I_P(X:Y\mid W)\le h+C\left(Ve^{-csd}+\log V+
                               \frac r d(\ell K+\beta K')\right).} \tag{1}
$$
This is mutual information averaged over $W$.
Here $s=1/h_*$, $\rho=\beta^{-3-2\epsilon}$,
$r=\lceil C_1\ell/s\rceil$, $K=\lceil C_2 V\rho\ell\rceil$,
$K'=K$ for $d<\beta^{12}$ and
$K'=\lceil C_2 V\ell/\beta^6\rceil$ otherwise.

## 1. Periods through $R^8$

At each $W$ apply [the first good cut (1)–(4)](overlap_spatial_separation_dec22.md),
blob **f602a64523044c3211d3535c1275aff49fde79a9**,
to the polynomial of the filter before the mass coefficient
is taken. A retained permutation uses at most $K$ short
bin crossings with multiplicity, and $K'$ other crossings.
There is a first cut in the middle third with at most
$16rK/d,16rK'/d$ crossings of the respective types.
At this cut the crossing entries are independent of both
arrays. Fix the row and column endpoint sets on each side
and for each type. Record the two degrees on each of the
four assignment rectangles. Earlier failures are determined
by the selected left endpoints of the crossings and the
left internal sum. The permutation signs separate by fixed
row and column reordering. Thus each record contributes one
product of separate polynomials in $\zeta$ at fixed $W$.
To extract $[\zeta^{4k}]$ split the degree between these
two polynomials, costing at most $4k+1$ products. No
positivity of either factor is required.

The short endpoint universe has size at most
$C(V/d)r(1+\beta^8)$ as in first good cut (4).
The binomial sum through $\lceil16rK/d\rceil$ therefore
costs $C(1+rK/d)\ell$ in the logarithm. Other endpoints
range over $12V(1+\lceil V^2\rceil)$ slots. Their cost is
at most $C(1+rK'/d)\log V$. Since $\log V\le C_B\beta$
here, including the cut, degrees and mass split gives
a representation of $F_*$ with $D_*$ separated products,
$$
             \log(2+D_*)\le C\left(\log V+
                             \frac r d(\ell K+\beta K')\right).    \tag{2}
$$

Use $g=\mathbf1_{\mathcal G}e^{-\operatorname{Tr}J_c/2}
|F_*|^{1/2}+e^{-V^2}$ and $dQ=g\,d\mu_\beta/\int g\,d\mu_\beta$.
For $E_d=CV e^{-csd}$, the filter gives
$$
 \int g\,d\mu_\beta\le C e^{E_d}\sqrt{2k+1}\,P_{2k},\qquad
 P\{g<e^{-E_d}p_{2k}/2\}\le 2e^{h-c V\ell/\beta^6}.
$$
Indeed the first summand of $g$ is between $e^{-E_d}p_*$
and $e^{E_d}p_*$. On the event in the second bound,
$p_\square-p_*\ge p_{2k}/2$. Use filter (4) and laws (2).
Since $p_{2k}\le p(1)=1$, the floor in $g$ makes
$\log(dP/dQ)\le h+E_d+C\log V+V^2$ on the support.
Outside that event the bound is $h+2E_d+C\log V$.
Thus $D_{\rm KL}(P\Vert Q)\le h+2E_d+C\log V$.
Conditionally the first summand is an absolute square
root of a sum of $D_*$ products. Apply [the product
envelope (2)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**,
to the product pure conditional and drop the nonnegative
marginal divergence of $W$. This proves (1) by (2).

## 2. Periods greater than $R^8$

Here a positive comparison can be made without a logarithm
of $N$ per transmitted slot. Use
$$
 T=\beta^6,\qquad t'=R^3,\quad v=e^{-t'},\quad J=\lceil(t')^2\rceil .
$$
By laws (2)–(3) and [massless boxes (2)](overlap_massless_boxes_dec23.md),
$$
 \begin{aligned}
 \log\|dP/d\mathbb P_v\|_\infty
 &\le N^3\beta^{-2}+2kt'+\log(Z_v/Z_0)\\
 &\le N^3\beta^{-2}+2V/R^2+C[N^3+V(1+\log t')/t']\le h.
 \end{aligned}                                                       \tag{3}
$$
At $\mathbb P_v$ the trace event of laws (3) still costs
$e^{-cV\rho}$ by its proof using (4) at $e^{-b_0\beta}$,
since $p(v1)\le p(e^{-b_0\beta}1)$ and $Z_v\ge Z_0$.
Keep the same columns at zero, the same $\mathcal G$,
and evaluate the polynomial directly at $\zeta=v$ with
the stated $J$. No coefficient in $\zeta$ is taken here.
Call its capped value $F_*$ again. For the uncapped value
at $z=w=1$, the singular lower bound $v$ gives
$$
 e^{-E_d}p(v1)\le
 e^{-\operatorname{Tr}J_c/2}|F(v,1,1)|^{1/2}
                                          \le e^{E_d}p(v1).        \tag{4}
$$
In fact $e^{-clJ+t'}\le C e^{-c'sd}$ bounds the log
cost per slot of the sign truncation, with $l=\lfloor d/200\rfloor$.
Use filter (1) for the divisor.

The first line of filter (3) still holds by $v\le e^{-2T}$,
and the second holds with factor $e^{CV e^{-T}}$ in place
of two, by the same ordered singular value comparison.
For $g$ as above the integrated difference on $\mathcal G$
between $g-e^{-V^2}$ and the middle expression of (4)
is at most $e^{-cV\ell/\beta^6} Z_v$. Indeed use the same
two tails as in filter §2, with no extraction cost.
The long tail incurs $CV e^{-T}+E_d$ in the exponent,
which is $o(V\ell/\beta^6)$ uniformly, since $sd/\ell$
grows at least as a positive power of $\beta$. Use the
pressure bound (2) of massless boxes at $T$.
Consequently $\int g\,d\mu_\beta\le 3 e^{E_d}Z_v$ and
$$
 P\{g<e^{-E_d}p(v1)/2\}\le
       e^h\left[e^{-cV\rho}+2e^{E_d-cV\ell/\beta^6}\right].
$$
As in §1, (3) and the positive floor give
$D_{\rm KL}(P\Vert Q)\le h+2E_d+C$.

For the other endpoints in (2) use subsets as in
[massless separation §3](overlap_massless_separation_dec23.md).
With $u=\lceil16rK'/d\rceil$ the full universe
$U=12V(1+J)$ satisfies
$$
 \log\sum_{\substack{0\le l'\le\min(u,U)\\\mathrm{subset\ sizes}}}
          \binom U{l'}\le u\log(e(1+U/u)),\qquad
           U/u\le C(1+R^6)R\beta^6.
$$
Thus the cost per allowed endpoint is $C_B\beta$, even
for arbitrarily large $N$. The short universe and first
cut construction are unchanged. This proves (2), then
(1) by the product envelope. There is no lower bound on
the mass in $P$ in either argument. The term $h$ in (3)
can exceed a single transverse area and must be shared
by many simultaneous copies of each test.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
