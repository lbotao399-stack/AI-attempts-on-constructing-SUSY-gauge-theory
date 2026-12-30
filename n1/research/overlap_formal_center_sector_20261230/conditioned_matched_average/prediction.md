# Recovering the conditional means with one- and two-link tables

We can remove **all** the higher interactions from the
within-mask posterior test on the untruncated spectral score,
even where (S5) gives no useful tail estimate. Throughout,
the distribution on exteriors is the exact matched one.

Use the notation of [exchange](exchange.md) (S3)–(S4).
Given the prefix design and common reading take the same
uniform suffix of $l$ links. Let $h=p_Y^l$ be the opposite
suffix density against uniform, viewed as a function of the
suffix string. Let $h_k$ be its orthogonal projection onto
support sizes $\le k$ in the product uniform decomposition,
including the constant. For example
$$
 h_2=1+\sum_i(p_i-1)+
                 \sum_{i<j}(p_{ij}-p_i-p_j+1)
$$
with $p_i,p_{ij}$ the conditional marginal densities at the
specified letters. This expression can take either sign.

For $X$, given $S,Z$, take the native posterior average $Q$
over the last $l$ links. Use
$$
 f=U-Q U,\quad R=C l\log N,\quad
 d=Q[h],\quad n=Q[h f],\quad d_k=Q[h_k],\quad n_k=Q[h_k f],
$$
evaluating the densities on the random $X$ suffix letters.
By (S1), $\|f\|_{\rm AC}\le R$ and $\|n\|\le R d$.
The actual conditional mean under matching (with the other
exterior integrated out) is $QU+n/d$ whenever $d>0$.
Define $v_k$ to be zero for $d_k\le0$, and otherwise $n_k/d_k$
radially clipped to radius $R$ in AC norm. This needs only
$Q U$ and the tables of probabilities and unnormalized first
moments of $U$ on strings of at most $k$ specified suffix letters
under $Q$, plus the corresponding probability tables under
the opposite prefix law. With $l=m_*$ their number of entries
is $O((1+lq)^k)$. They still involve genuine gauge integrals.

## Error uniform in node number

For $k=1,2$ and $\alpha$ of [probes](probes.md) (P1),
$$
 E_m\left\|E_m[U(X)\mid S,Z]- (Q U+v_k)\right\|_{\rm AC}
       \le C l\log N\,(l\alpha)^{(k+1)/2} .                       \tag{S6}
$$
In particular at $l=m_*$, $k=2$ gives $o(1)$ for all
$a+b<1/2$, even at the first node where there is no prefix.
Indeed the power of $\beta$ apart from logarithms is
$1+a+3(a+b-3/2)/2<0$. For $2a+b<1/2$ even $k=1$
suffices. The stronger (J5) of [pair](pair.md) removes the explicit
resolution loss and gives this single-link conclusion
for all $a<1/4$ with $a+b<1/2$.

To prove (S6) the deterministic estimate at each exterior is
$$
 \|n-d v_k\|\le2(\|n-n_k\|+R|d-d_k|)
                    \le4R Q|h-h_k|.                              \tag{S7}
$$
For $d_k>0$ use $\|n_k-d_k v_k\|=(\|n_k\|-R d_k)_+$
and $\|n\|\le Rd$. For $d_k\le0$ bound $\|n\|$ directly.
The exterior density relative to the normalized prefix law
times uniform suffix design is $P(m-l)d/P(m)$, so no inverse
of a possibly tiny matched exterior mass occurs in the error
integral. By the support bound used for (S4), on good prefixes
$$
 E_{\rm design} U_0[(h-h_k)^2]
    \le \sum_{i>k}\binom li\alpha^i
    \le C(l\alpha)^{k+1}.
$$
The expectation of $Q|h-h_k|$ over exteriors and suffix
design uses the weight $p_X^l$ against uniform on letters,
bounded in root mean square there by $1+O(l\alpha)$ after
design averaging. Apply Cauchy. Bad prefixes in (B1)
cost exponentially little as the crude bound on
$|h|+|h_k|$ is $O(q^l+(1+lq)^k)$.
This proves (S6).


### Even at the last node, with no prefix

The argument extends to **erasing the full mask in the posterior
predictor at every node** using larger tables, still of size
$N^{o(1)}$ per design and history in number of entries.
Take $l=m$, use empty prefix throughout and choose, with
$\epsilon>0$ fixed,
$$
 k=\min\{m,\lceil C_\epsilon(m\alpha+\log\beta)\rceil\}.
$$
Then
$$
 E_m\left\|E_m[U(X)\mid S,Z]-(Q U+v_k)\right\|_{\rm AC}
                        =O(\beta^{-\epsilon}).                     \tag{S8}
$$
Indeed there is no prefix exception. The $p_X^m$ factor costs
at most $e^{m\alpha/2}$ in root mean square and $1/P(m)$ costs
at most $e^{C m s_*}$. For $k<m$, (S7) thus costs
$$
 C m\log N\,e^{C' m\alpha}
    \left(\sum_{i>k}(e m\alpha/i)^i\right)^{1/2}.
$$
Choose $C_\epsilon$ large enough to make the series at most
$2^{-k}$ and absorb both the exponential cost and the fixed
power of $\beta$. At $k=m$ the formula is exact. Since
$m\le C\beta^{a+2}/(\log\beta)^2$,
$(m\alpha+\log\beta)\log(2+mq)=o(\log N)$. This proves
the size claim and $k/m=o(1)$ even at the smallest node.
For $m\le\beta^{3/2-b-\eta}$ with fixed $\eta>0$, the same
proof uses just a constant $k=k(\eta,\epsilon)$ since
$m\alpha\le\beta^{-\eta+o(1)}$.

All of these conclusions hold with $X,Y$ reversed. They also
give integrated first-mean comparison for the remaining score
of CF/moments by using the full $U$ predictor and the final
estimate in [exchange](exchange.md). There is no assertion
that the same oscillation proof works directly for a
discontinuous responsive-link selection.


## An exact randomized alternative

There is an exact version of (S2) useful also for the second
reading. It uses the **full** histograms. Keep the same exact
matched fields and readings, then generate one common pair of
auxiliary labels. For $T=X,Y$ let $\rho_T(c\mid h)$ be stochastic
rounding of $p_T(h)$ to adjacent levels in
$$
       0,\ e^{-L},\ 2e^{-L},\ 4e^{-L},\ \ldots
$$
ending at the first level at least $q^m$, with $L$ from (S2).
Use linear barycentric probabilities so the mean is $p_T(h)$.
On a matched string draw the two labels conditionally
independently by the **size-biased** rules
$$
       \gamma_T(c\mid h)=c\,\rho_T(c\mid h)/p_T(h).
$$
No zero-density reading has matched mass. Given $S,Z_X,c_Y$
predict any bounded function of $X$ by its posterior under the
native $X$ law using the **ordinary** channel $\rho_Y$ for
the auxiliary observation, with $Z_X$ optional. This recovers
its exact matched marginal conditional mean because
$$
    p_Y(h)\gamma_Y(c\mid h)=c\,\rho_Y(c\mid h).                    \tag{S9}
$$
The zero-density case on the right is zero for every level.
The constant factor cancels in each posterior of positive
mass. Reverse roles for $Y$. Each predictor ignores the label
of its own side. There are $O(\log\beta)$ bits in the common
pair. The dyadic levels keep each change of likelihood bounded
by two above the small special interval.

For CF/matching $f_2$ predict $U,U^2,V_2$ separately, using a
fresh independent matched triple and labels for the primed
terms. Use the conditional second raw moment for the diagonal
terms and multiply first moments only across independent copies.
The exact expectation follows by linearity. This is an identity
under the matched distribution of codes and exteriors, without
control of the difference between the two posterior means or
a reduction of the cost of computing the two full histograms.


## What precision would also permit changing the exterior weights?

For linear expectations one can pay for the whole marginal
weight including its baseline, using higher degree. Fix
$B>0$ and take
$$
 k=\min\{m,\lceil C_B\log N/\log\beta\rceil\}
$$
with empty prefix. The native $(S,X)$ marginal, **including**
all exterior links, has matched multiplier $p_Y^m(H)/P(m)$.
Replace $p_Y^m$ by the positive part of $h_k$ and renormalize
this marginal globally. Its total variation distance from
the actual marginal is $O(N^{-B})$ at every node. Indeed
$|p_Y^m-(h_k)_+|\le|p_Y^m-h_k|$. In the proof of (S8)
drop $Cm\log N$ and retain the sharper tail
$2(e m\alpha/(k+1))^{k+1}$ for the sum under the root.
For $k<m$, $e m\alpha/(k+1)\le\beta^{-(1/2-a-b)/2}$
eventually. The normalization loss is $N^{o(1)}$ by (P1),
so a sufficiently large $C_B$ gives the claim, including
the error of global renormalization by the triangle inequality.
At $k=m$ it is exact. The other marginal obeys the same
bound. This compares positive **marginals** only. It does
not give a replacement of the joint exterior pair law. Taking
$B>8$ suffices even for bounded $O(V^2)$ scores and independent
replicas in the second reading. For the first node this more
expensive prescription eventually uses **all** labels.
It does not license using (S6)'s one- or two-link tables
to replace the exterior weights at order-one accuracy.
