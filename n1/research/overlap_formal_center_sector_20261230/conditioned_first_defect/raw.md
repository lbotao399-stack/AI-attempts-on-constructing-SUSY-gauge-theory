# Raw rank observations and the low-order covariance price

Here is a complementary result to [probes](probes.md). Keep its
$G,P_T,w_T,s_*$ and (H1). Use the same $d=V/8$ links. Take $m$
distinct uniformly sampled labels in order, independently of
the field, recording the design $S$. Observe their **individual**
conditional pure ranks in $q=2^l$ equal dyadic bins each. Use
$H\in(\mathbb F_2^l)^m$ for these raw readings and $U$ for their
uniform product law under $G$. No scrambling or sums are used.
Write $Y=\sum_i d_i(x)$ in CE/defects (C2). Take
$$
   m\le C\beta^a,\qquad q\le C\beta^b,\qquad a,b\ge0 .
$$
The letters $a,b$ here denote growth exponents only.

## A bound for genuine many-link correlations

For $a+b<5/2$ and fixed $L>0$, take
$$
 K=\left\lceil
 \frac{8(L+10)}{5/2-a-b}\frac{\log N}{\log\beta}\right\rceil .
$$
At fixed design write $\Pi_{\ge K}$ for projection onto Walsh
characters that are nonconstant on at least $K$ **different links**.
Thus the complementary projection uses only marginal readings
on fewer links. For any real $|f|\le w_T$ independent of design
and any allowed exterior observation $Z$ of [probes](probes.md),
$$
 E_{S,G_Z}\|\Pi_{\ge K} G[f\mid Z,H]\|_{L^2(U)}
                         = O(N^{-L-9}).                           \tag{U1}
$$
For $Z$ empty the same estimate holds with root mean square over
designs. The claim is useful when $K\le m$. For example one can
take $m\asymp\beta^{11/10}$ and $q\asymp\beta^{1/4}$.

Indeed at support size $j\le m$ apply (H6) with one label per
group, $s=j$, $\theta=j/(d s_*)$. The active labels in this
design are uniform distinct ones as required there. The proof
of (H6) uses arbitrary **fixed** nonzero frequencies, so one
may set all $R_i$ to the identity. Interpolate and integrate
as in (H7), retaining the frequency count $\binom mj(q-1)^j$.
The cost at level $j$ is bounded by
$$
 \left(\binom mj (C q s_*)^j\right)^{1/2}
 \le (C m q s_*/j)^{j/2}.                                         \tag{U2}
$$
For $j\ge K$ the base is at most
$\beta^{-(5/2-a-b)/2}$ eventually by $\beta\asymp\log N$.
The geometric sum proves (U1). In particular it controls
unnormalized conditional moment densities in AC by applying
the estimate at each $x$ to the three normalized derivative
tests at the end of [probes](probes.md), times $w_T$. Integration
in $x$ costs at most $O(V^2)$ for the raw moments up to second
order. This step uses Tonelli and Minkowski and makes no division
by an exceptional conditional mass.

## Matching in a common measure without deleting mismatched histories

Now take $Z$ empty and $a+b<3/2$. For each design put
$p_T=G[w_T\mid H]$ and $Y_T=E_{P_T}[Y\mid H]$, setting undefined
means to zero. The overlap weight $p_\mathcal I p_\mathcal A$
has design-averaged integral $1+O(mq s_*)=1+o(1)$.
Indeed (U2) gives
$E_S\|p_T-1\|_2^2\le (1+Cq s_*)^m-1=O(mq s_*)$ and the two
linear terms integrate to zero. Use **unnormalized** overlap here,
since a relative $o(1)$ error could cost an unbounded amount.
For a frequency $v$ let $|v|$ count active links and put
$$
 c_T(v)=E_{P_T}\chi_v(H),\qquad
 b_T(v)=E_{P_T}[Y\chi_v(H)],\qquad
 \chi_v(H)=(-1)^{v\cdot H}.
$$
Then in the AC norm
$$
\begin{split}
 g_{\mathcal A,1}-g_{\mathcal I,1}
   ={}& E_{S,U}\left[p_\mathcal I p_\mathcal A
                   (Y_\mathcal I-Y_\mathcal A)\right]\\
      &-E_S\sum_{0<|v|<K}
      \{c_\mathcal A(v)b_\mathcal I(v)-c_\mathcal I(v)b_\mathcal A(v)\}
      +O(N^{-L}).                                                \tag{U3}
\end{split}
$$
In fact $p_T$ and $p_TY_T$ have respective Fourier coefficients
$c_T(v), b_T(v)$. Multiply and integrate with the opposite
density. The zero frequency contributes precisely the left side.
For the omitted terms differentiate $b_T$ in $x$, divide by $3V$
and use (U1) with $f=w_TY'/(3V)$ almost everywhere. Cauchy on
frequencies and designs with (U1) for $w_{T'}$ then integration
in $x$ bounds the tail even with the absolute values taken
inside the sum. Without any matching, the same calculation
using (U2) gives $O(V m q s_*)$ for the entire covariance price.
This latter bound need not be order one.

Thus matching the common-reading term alone leaves a signed
sum of explicit low-order correlations. Bounded AC norms for
these two terms separately would suffice. The second term uses
no empty-support means. Its first-support part, for instance,
uses just the two sectors' rank histograms and their correlations
with the spectral deficit. Every conditional and mixed moment
uses the actual event and the clipped determinant with all hard
factors. No cost for rare readings is silently discarded. Neither
the matched term nor the low-order price is bounded here at the
required scale.
