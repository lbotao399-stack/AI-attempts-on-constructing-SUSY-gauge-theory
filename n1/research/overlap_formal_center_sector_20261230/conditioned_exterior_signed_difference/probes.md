# The signed large-slope term depends on one product of counts

Use CM = conditioned_matched_average at
`51077b86d69e8984500aeeac676e66995771dbd7`,
CF/matching
(T1)–(T4) at `c58ea1dab5f8e20f96645ed08d7d4223796eb34f`
and CE/defects (C4) at `93a114007a00833e22d218fd022e851dee9551d4`.
Use CM's exact first reading and all of those input hypotheses,
including the lower pressure estimates in each of the two fixed
events. The clipping height, corrected gauge weight and rank
functions stay fixed at every length. No fitted parameter changes.

The result applies directly to the signed large-slope residual
in CM/probes (P7). It cancels arbitrary fine-scale variation
with signed mean zero on thin **product** strips, even on pairs
of widely separated counts. It also bounds the part with very
close counts in absolute value. Finally, a positive expansion
reduces the residual through **all** nodes to
$O(\log N/\log\beta)$ AC-valued moments of one scalar at the
first node. Neither their required size nor the baseline bound
is proved.

## 1. Current between counts

As in CM, $a,b$ are design exponents, $\gamma=a+b<1/2$,
$d=V/8$, $V=N^4$, $\beta\asymp\log N$,
$q\le C\beta^b$, $m_*=\lceil\beta^a\rceil$ and
$m_j=m_*(1+j^2)$ for $0\le j\le n=O(\log N/\log\beta)$.
Put $\alpha=C_0 q s_* /(1+\log q)$ as in CM (P1).
For independent actual fields $X\sim P_\mathcal I$ and
$Y\sim P_\mathcal A$ before matching, use
$$
 K=\#\{i:H_i(X)=H_i(Y)\},\quad D(k)=qk/d-1,\qquad
 h(k)=E_0[U(X)-U(Y)\mid K=k].
$$
Here $U=\sum_i d_i(x)$ counts all excess quaternion lines
on the opposite Weyl space including accidental kernels.
Every law still includes its own full hard determinant.
Write $\mu_m$ for the law of $K$ under $E_m$ and $\mu_*$
for $\mu_{m_*}$. Since $W_m=q^m\binom Km/\binom dm$ is
constant at fixed $K$, $h$ stays the same after matching.
We use only positive-mass counts.

For $k>k'$ put $\Delta=D(k)-D(k')>0$,
$A=h(k)-h(k')$ and
$$
 T=A\left(1-\frac{\beta^c\Delta}{\|A\|_{\rm AC}}\right)_+,
 \qquad 0\le c<9/4-a/2-3b/2 ,
$$
setting $T=0$ when $A=0$. Use the CM (P7) choice of $c$.
Put $\ell_m=P(m+1)/P(m)$ and $b_m=d/[(d-m)\ell_m]$.
Then the unknown term in (P7) for $s=1$ is exactly
$$
 \mathcal R_j=\sum_{m=m_*}^{m_j-1}\sum_{k>k'}
       b_m\,\mu_m(k)\mu_m(k')\,\Delta\,T(k,k').                    \tag{D1}
$$
The half cancels on ordering the two independent counts.
The coefficients are positive. For example their mass including
$\Delta$ crossing a fixed cut $k'<u\le k$, summed over $m$,
is exactly $\mu_{m_j}[u,d]-\mu_*[u,d]\in[0,1]$, by applying
the same identity to the step function at $u$.

Put $r=m_j-m_*=m_*j^2$, $\tau_m^2=\operatorname{Var}_{\mu_m}D$
and $J=V\beta^{-4-1/100000}$. By CM (P1)–(P3),
$b_m\asymp1$, $\tau_m\le C\alpha$ and
$\sum_{m=m_*}^{m_j-1}\tau_m^2\le C\alpha\min(1,r\alpha)$.
In addition,
$$
 E_{\mu_m}\|h\|_{\rm AC}^2\le C J^2,\qquad
 \sum_{m=m_*}^{m_j-1}\sum_{k>k'} b_m\mu_m(k)\mu_m(k')\,\Delta
                  \|T(k,k')\|_{\rm AC}
 \le C J\min(r\alpha,\sqrt{r\alpha}).                              \tag{D2}
$$
For the first inequality use conditional Jensen.
In either original law the number of quaternion lines with
$a_i\le t^2$ exceeds $C J$ with probability $\le e^{-c' M}$
by CE (C4), $M=V\beta^{-3-1/100000}$.
The cost $q^m/P(m)\le e^{o(M)}$ at all intermediate lengths
is absorbed in this tail. The count bounds $\|U\|_{\rm AC}$
and is at most $3V$. The second estimate follows from
$\|T\|\le\|h(k)\|+\|h(k')\|$, Cauchy on counts and then on $m$.
This use of pressure bounds a weighted error only.

For example the terms with $0<k-k'\le\beta^{5/2}$ in (D1)
cost in absolute norm at most
$$
 C J r q\beta^{5/2}/d\le C j^2\beta^{\gamma-3/2-1/100000}.
$$
Since $j\le C\beta$ this is $O(j^{1/2+\gamma})$ uniformly.
At distance through $\beta^{3/2}$ the bound is even $o(1)$.
There is no smoothness requirement on $h$ even between
neighboring counts. The slope $A/\Delta$ may be large there.

## 2. Cancellation on thin product strips

We may work with all pairs, or set $T$ to zero on any fixed
subset, for example the just-controlled close pairs. Restrict
to $|D(k)|,|D(k')|\le 2\alpha$, at cost $O(e^{-c'N})$ by
CM (P1), $b_m\le C$ and the deterministic polynomial bounds.
Write $\sum^\circ$ for the resulting ordered good pairs.
On them put
$$
 z=(1+D(k))(1+D(k')),\qquad
 a_m=\frac{P(m_*)}{P(m)}
              \prod_{u=m_*}^{m-1}\frac{d-qu}{d-u}.
$$
All multiplicative factors are positive for large $N$.
Then, uniformly over the nodes,
$$
 \mathcal R_j=\sum_{m=m_*}^{m_j-1}
 b_m a_m^2\sum^\circ\mu_*(k)\mu_*(k')\,\Delta\,z^{m-m_*} T(k,k')
       +o_{\rm AC}(1).                                             \tag{D3}
$$
For a masked $T$ use the same mask in (D1). In particular
within every fixed product $kk'$ only the signed mean with
weights $\mu_*(k)\mu_*(k')\Delta$ is needed.

Indeed $\mu_m(k)/\mu_*(k)=a_m\prod_{u=m_*}^{m-1}(k-u)/(d/q-u)$
at these counts. The departure of each factor divided by
$qk/d$ from one has absolute value
$$
 \left|\frac{(qu/d)D(k)}{(1-qu/d)(1+D(k))}\right|\le C q u\alpha/d .
$$
Hence the pair weight has relative error $O(m_n^2 q\alpha/d)$
on replacing it by $a_m^2 z^{m-m_*}$. Freezing the depletion
factor at the **central count** $d/q$ before approximating gains
$\alpha$ here. Multiplication by (D2) costs at most
$$
 C J\sqrt{m_n\alpha}\,m_n^2 q\alpha/d
 \le\beta^{-5/4+(5/2)\gamma-1/100000+o(1)}=o(1)
$$
since $m_n\le C\beta^{2+a}$. This proves (D3), including
the normalization cost. One cannot replace $a_m$ by one
in this argument.

For a stronger averaging statement, partition the $z$ axis
into intervals of length $\delta=q\beta^2/d$. In each interval
replace $T$ in (D3) by its mean with weights
$\mu_*(k)\mu_*(k')\Delta$. Ignore empty intervals.
For any fixed $m$ the factor $z^{m-m_*}$ has relative variation
$O(r\delta)$ there since $z\ge1/2$ and $r\delta=o(1)$.
Subtract its value at a single representative before estimating
the error. By the triangle inequality within each interval the
averaged norm costs at most the average norm. By (D2) and the
relative comparison just proved, this replacement costs
$$
 C J\sqrt{r\alpha}\, r\delta
 \le j^3\beta^{-11/4+(3/2)\gamma-1/100000+o(1)} .
                                                                    \tag{D4}
$$
This is $O(j^\theta)$ with any
$\theta>1/4+(3/2)\gamma$ less than one. Thus **all**
within-strip deviations from the signed mean have sublinear
cost, including far pairs and arbitrary sign oscillations of
the radial tail in (P7). The statement includes the case of
a singleton strip where there is no deviation.

## 3. A positive expansion in only one variable

There is an alternative to the fine strip averages that needs
far fewer statistics. Put $z_0=(1-2\alpha)^2$ and
$v=(z-z_0)/(8\alpha)\in[0,1]$. On the same ordered good pairs,
define for $i\ge0$
$$
 C_i=\sum^\circ\mu_*(k)\mu_*(k')\Delta v^i T(k,k'),\qquad
 B_i=\sum^\circ\mu_*(k)\mu_*(k')\Delta^2 v^i .
$$
Use $v^0=1$. The same mask may be used for $B_i$ and $C_i$
or the mask omitted on $B_i$ for a larger bound. These are
AC-valued and scalar statistics respectively. They use **only**
the count law and conditional profile at the first node.
Take $p=\lceil C_1\log N/\log\beta\rceil$ with
$C_1=40/(1/2-\gamma)$. Put
$$
 w_{ji}=\sum_{\substack{m_*\le m<m_j\\m-m_*\ge i}}
      b_m a_m^2\binom{m-m_*}i z_0^{m-m_*-i}(8\alpha)^i .
$$
Then
$$
 \mathcal R_j=\sum_{i<p}w_{ji}C_i+o_{\rm AC}(1),\qquad
 \sum_{i<p}w_{ji}B_i\le C\alpha\min(1,r\alpha).                    \tag{D5}
$$
Although the weights can use all the scalar normalizers, those
too are determined from the first-node count law through
$P(m)/P(m_*)=E_{\mu_*}[W_m/W_{m_*}]$ for $m\ge m_*$.

For the proof expand $z^{m-m_*}=(z_0+8\alpha v)^{m-m_*}$.
The relative tail from $p$ is the upper probability from $p$
for a binomial with $m-m_*$ trials and success rate
$8\alpha v/z\le16\alpha$. The expected number of successful
$p$-subsets bounds this by $(16 e m_n\alpha/p)^p$.
Eventually $16 e m_n\alpha/p\le\beta^{-(1/2-\gamma)/2}$,
so the relative error is at most $N^{-20}$.
This suffices by (D2). For the second assertion take the full
positive expansion and bound by twice the exact weight as in
(D3). Then use $\sum_{k>k'}\mu_m(k)\mu_m(k')\Delta^2=\tau_m^2$.


### Unconditional cancellation of the orthogonal component

One can identify a single part of the actual radial tail with
vanishing contribution simultaneously to every node, without
assuming its measured moments small. On the good ordered pairs
with $\mu_*(k)\mu_*(k')>0$ put
$$
 \nu(k,k')=\Delta\sum_{m=m_*}^{m_n-1} b_m\mu_m(k)\mu_m(k'),\qquad
 \psi_i(k,k')=\frac{\Delta\mu_*(k)\mu_*(k')}{\nu(k,k')}v^i .
$$
Here $\nu$ is a finite measure, distinct from the overlap index.
Its mass $M_\nu$ is at most $C\sqrt{m_n\alpha}$, by Cauchy and
the variance sum as in (D2). If there are no such pairs the
conclusion is immediate. In $L^2(\nu)$ let $\mathcal P$ be the
orthogonal projection onto the span of the $\psi_i$, $0\le i<p$,
ignoring dependencies. Apply this **same** finite matrix at
each $x$. Then
$$
 \sup_{j\le n}
 \left\|\sum_{m=m_*}^{m_j-1} b_m
    \sum^\circ\mu_m(k)\mu_m(k')\Delta[(1-\mathcal P)T](k,k')
 \right\|_{\rm AC}=o(1).                                          \tag{D6}
$$
Apply any fixed mask to $T$ before projection. The projection
can mix masked and unmasked pairs, so the summation in (D6)
uses **all** good pairs.

Indeed $T(0)=0$ and the radial factor, fixed by the AC norm,
is independent of $x$. The derivative of $U$ is bounded almost
everywhere by the number of lines through the original threshold.
By conditional Jensen and the very same tail proof as in (D2),
$$
 \int_0^1\|\partial_x T\|_{L^2(\nu)}^2\,dx
       \le C J^2 M_\nu+e^{-c'M}.
$$
To see the mass factor explicitly, before conditioning on
$(k,k')$ bound the squared derivative difference by $C J^2$
when all four counts are below $C J$. On the rest use $CV^2$
and $\Delta\le q$, then sum the exponentially small costs.
The orthogonal remainder satisfies the same estimate by
contraction. Cauchy now bounds its integrated AC norm against
$\nu$ by $C J M_\nu+e^{-c'' M}$. Thus replacing the exact
weights by (D3) and truncating the positive expansion as in
(D5) still costs $o(1)$ on that remainder, uniformly in $j$.
Every retained moment vanishes by orthogonality, proving (D6).
No smoothness of $h$ or lower bound on a nonzero count mass
enters. This is a dimension and cancellation bound, without a
claim that the discarded component must be large on the actual
law.

### A test for what remains

For example a sufficient input for the residual is
$$
              \|C_i\|_{\rm AC}\le C\beta^c(1+i)^\eta B_i
         \quad(0\le i<p),\qquad 0\le\eta<1/2 .                    \tag{D7}
$$
This tests signed averages of the true slope excess $T/\Delta$
under positive measures. It allows cancellations between widely
separated pairs and large slopes of opposite signs.
For each $m$ the weights from the expansion after division by
$z^{m-m_*}$ are binomial probabilities of mean $\le16 r\alpha$.
Jensen thus costs at most $(1+16r\alpha)^\eta$ in the proof
of (D5). Consequently
$$
 \|\mathcal R_j\|_{\rm AC}
 \le C\beta^c\alpha\min(1,r\alpha)(1+r\alpha)^\eta+o(1).
$$
Take $2\eta\le\theta<1$ sufficiently near one. The last two
factors after $\alpha$ cost $O((r\alpha)^{\theta/2})$, and
$c<3/2-b+(3/2-a-b)\theta/2$ by the assumed strict margin.
This proves the required $O((1+j)^\theta)$ under (D7).
One may omit the close pairs controlled in §1 from (D7),
enlarging $\theta$ if necessary.

The input (D7) here is separate from CE/defects (C7) on high
connected coefficients. These estimates leave open the first
node $F_{m_*}$ itself and the required comparison of the
remaining signed moments. They do not bound the full matched
first reading or any physical row estimate.


## 4. A one-copy test requiring no conditional profile table

For (D7) without masks use $A=h(k)-h(k')$ in place of $T$.
The new moments $C_i^A$ differ from $C_i$ by at most
$\beta^c B_i$ in AC norm. Thus the two versions of (D7)
are equivalent up to adding one to the constant.
Use $G_0=\{|D|\le 2\alpha\}$ and
$u=(D+2\alpha)/(4\alpha)\in[0,1]$ there. In **one** actual
matched pair at length $m_*$ set
$$
 M_j=E_{m_*}[\mathbf1_{G_0} u^j],\qquad
 Z_j=E_{m_*}[\mathbf1_{G_0} u^j (U(X)-U(Y))].
$$
Use $u^0=1$. These are unnormalized on the good set.
Write $b_{i,\ell s}$ for the coefficients of
$$
 v^i=\left[(1-2\alpha)(u+u')/2+2\alpha u u'\right]^i
         =\sum_{\ell,s} b_{i,\ell s} u^\ell (u')^s .
$$
The coefficients are nonnegative, symmetric and sum to one.
Since $\Delta=4\alpha(u-u')$ on ordered pairs, symmetry
extends each sum to all good pairs with a factor $1/2$,
including equal counts with zero contribution. Independence
of the two copies then yields
$$
 \begin{aligned}
 C_i^A &=4\alpha\sum_{\ell,s} b_{i,\ell s}
                   (Z_{\ell+1}M_s-Z_\ell M_{s+1}),\\
 B_i &=16\alpha^2\sum_{\ell,s} b_{i,\ell s}
                   (M_{\ell+2}M_s-M_{\ell+1}M_{s+1}).
 \end{aligned}                                                     \tag{D8}
$$
Thus (D7) can be tested from moments through $p+1$ only,
with no separate inversion at a rare count. It is invariant
under addition of a deterministic AC function to the score.

A different sufficient estimate even allows **linear growth**
in the moment order. Put $H_\ell=Z_\ell/M_\ell$ when defined.
Let $r=m_j-m_*$ as above and
$$
 w_\ell=\binom r\ell(1-2\alpha)^{r-\ell}(4\alpha)^\ell M_\ell
       \qquad(0\le\ell\le r).
$$
Uniformly over $j$, omitting zero weights and using the same $p$,
$$
  F_{m_j}=\frac{\sum_{\ell<p}w_\ell H_\ell}{\sum_{\ell<p}w_\ell}
               +o_{\rm AC}(1),\qquad
  \frac{\sum_{\ell<p}\ell w_\ell}{\sum_{\ell<p}w_\ell}
                     \le C r\alpha .                             \tag{D9}
$$
Here $F_m$ is the original normalized first reading and sums stop
at $r$ if necessary. To prove this, restrict to good counts
using CM (P1) and the deterministic score bound. Replace the
single count likelihood by $a_{m_j}(1+D)^r$ as in (D3) with
uniform relative error $O(m_n^2 q\alpha/d)$. For normalized
means the AC cost is at most $C J m_n^2 q\alpha/d=o(1)$
by (D2), since $2\gamma-3/2<0$.
Expand $(1-2\alpha+4\alpha u)^r$ and omit terms at and above
$p$. The relative omitted part at each count is bounded as in
(D5) using success rate $4\alpha u/(1+D)\le8\alpha$.
The retained terms give (D9) after normalization, with the
constant likelihood factor canceled. The first moment assertion
follows from the same binomial mean bound, as truncating above
cannot increase that mean.

In particular $H_0=F_{m_*}+o_{\rm AC}(1)$. An independently
testable sufficient estimate for the entire change across
nodes is $\|H_\ell-H_0\|_{\rm AC}\le C(1+\ell)$ for all
defined $H_\ell$, $\ell<p$. Indeed $r\alpha\le
C j^2\beta^{\gamma-3/2+o(1)}=O((1+j)^\theta)$ for every
$1/2+\gamma<\theta<1$. The same conclusion holds under a
uniform bound on each adjacent increment when all moments
are positive. Since (D9) controls the full variation from
the first node under that hypothesis, subtracting the already
bounded term in CM (P7) also controls the signed large-slope
term. Neither the hypothesis on $H_\ell$ nor (D7) is established
for the interacting law.
