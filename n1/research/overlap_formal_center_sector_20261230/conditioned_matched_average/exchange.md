# Which observations can be forgotten inside the sampled mask?

Fix a length $m=m_j$ from CF/matching (T1). Write $P_X=P_\mathcal I$
and $P_Y=P_\mathcal A$ for the top laws of [the setup](README.md).
Use $U=U_1$, $q$, $\beta$ and $s_*$ as there. Here $S$ denotes
the **full** uniform ordered design and $H$ the individual raw
rank string. For $T=X,Y$ put
$$
  p_T(h)=q^m P_T(H=h\mid S).
$$
The $p$'s depend on $S$. They are computed separately under
the two laws, without jointly fixing any exterior. Matched
expectation $E_m$ uses $\Omega_m/P(m)$ of (T4), with (P1) of
[probes](probes.md). The exterior $Z_T$ contains all links of
$T$ except those in $S$. Each field retains its own exterior.
A score with a bar below is always averaged under the indicated
original single law, with its full hard product and removals.

## Oscillation cost

For any two admitted interiors $u,v$ of the same $Z_T$ in
the same event, including both signs at fixed absolute index,
$$
 \|U(u)-U(v)\|_{\rm AC}\le C m\log N.                             \tag{S1}
$$
Indeed the common-image calculation of [coarse](coarse.md) (E2)
with $u$ the reference gives a rank $C m\log N$ change of $D$
plus norm error $\eta\le N^{-40}$. For the rank change the
singular counting functions differ by at most the rank at every
threshold by min–max. For the norm change ordered singular values
move by at most $\eta$. For each value the clipped endpoint
$(1-\sigma^2/t^2)_+$ is $2/t$-Lipschitz on the nonnegative
axis, and distance between two such clipped ramps in AC norm
is the distance of their endpoints. Integrate the rank bound
using (E1) with $l=1$ and the common forced correction. Add
$O(V\eta/t)$ from the norm error. This proves (S1). It makes
no claim about the variation of the density on interiors.

## One common message for both fields

Use the *same* partition of rank strings on both sides at
given $S$. It depends only on the two lists $p_X,p_Y$, never
on the realized exteriors. For either positive density above
$e^{-L}$ record the integer $\lfloor\delta^{-1}\log p_T(h)\rfloor$,
otherwise record a special symbol. Choose
$$
 \delta=\beta^{-1-\epsilon}/m,\qquad
 L=(m+2)\log q+50\log N,\qquad \epsilon>0.
$$
Write $C(H)$ for the pair of recorded values. There are
$O((1+(L+m\log q)/\delta)^2)$ messages, so at most $O(\log\beta)$
bits at **every** node. In contrast $m\log_2 q\ge\beta^a$
for the individual readings. The message depends on the actual
two normalized histograms. No assertion of efficient computation
of these lists is made.

Under $P_T$ use
$$
      B_T= E_{P_T}[U\mid S,Z_T,C(H)] .
$$
Keep the distribution of $(S,Z_X,Z_Y,C)$ **exactly matched**.
Then uniformly at all nodes,
$$
       \|E_m[U(X)-U(Y)]-E_m[B_X-B_Y]\|_{\rm AC}
                         \le C_\epsilon\beta^{-\epsilon}.         \tag{S2}
$$
This is an estimate of the within-message contribution of the
actual conditional spectral means, after observing *every*
unsampled link on both sides. It is for the linear reading.

Indeed the $(S,X)$ marginal has likelihood $p_Y(H)/P(m)$
relative to the uniform design times $P_X$. Hence conditional
on $S,Z_X,C$ alone the likelihood relative to the $P_X$ posterior
is $p_Y(H)$ divided by its local mean. On an ordinary cell this
lies between $e^{-\delta}$ and $e^\delta$. Use (S1) on the centered
score. The special case $p_Y\le e^{-L}$ has matched probability
at most $e^{-L}/P(m)\le N^{-40}$ by (P1). Even a $6V$ cost
there suffices. Repeat for $Y$. The proof gives the sum of
the two marginal conditional errors in expected AC norm.
Conditioning also on the other exterior in this calculation
would change the likelihood, and no such bound is used.


Explicitly the marginal on $S,Z_X,C$ used here has factor
$E_{P_X}[p_Y(H)\mid S,Z_X,C]/P(m)$ relative to its native law.
Its exact computation may still require individual readings.
Substituting a cell midpoint into that factor on a score of
size $V$ need not be accurate. Equation (S2) concerns only the
test on the actual matched history, with an error independent
of the size of its exterior-dependent baseline.

## Resampling with no message

There is a stronger erasure for part of the score which uses
neither full histograms nor quantization for the predictor.
Keep a prefix of $m-l$ ordinary matches and take any suffix of
length $1\le l\le m_*$, including the entire first node if desired.
For $X$ keep **all** links except the $l$ suffix links,
calling this information $Z$. The prefix readings are known
from it. Let $X'$ be a fresh draw of those links under
$P_X(\cdot\mid S,Z)$, given $S,Z$ independently of the rest,
even under $E_m$. The draw need not match any suffix readings.
Use the analogous $Y'$ on the other side. In particular
$E_m U(X')$ integrates the ordinary posterior given the full
suffix exterior against its matched distribution. The following
bound applies for each side separately.

Write $D_X=U(X)-U(X')$ in this section only. Decompose
$D_X=A_X+T_X$ radially in AC norm, cutting at $R>0$, so
$A_X$ has norm $\le R$ and $T_X$ has norm
$(\|D_X\|_{\rm AC}-R)_+$. Then
$$
 \boxed{\quad
 \|E_m D_X-E_m T_X\|_{\rm AC}
              \le C R\sqrt{l s_*} .\quad}            \tag{S3}
$$
The same holds for $Y$. One may replace $A_X$ by any
antisymmetric function of $(S,Z,X,X')$ alone bounded by $R$, with the residual
adjusted accordingly. In particular one may keep just the
part on pairs where $\|D_X\|\le R$.


To prove this, first work in the normalized prefix law, before
any suffix matching. Given the prefix design and common reading,
the fields have independent single-event posterior laws. For
the $X$ side average the suffix matching factor over **only**
the $Y$ posterior, with no $Y$ exterior observed. This yields
the relative density $p_Y^l(H_{\rm suffix}(X))$ of its suffix
histogram against uniform, conditional on its prefix. In this
prefix law, conditional on $S,Z$, the two $X$ interiors are
independent with the same actual restricted law. Thus
$$
 E_m A_X=
 \frac{P(m-l)}{2P(m)}
 E_{\rm pre}\big[(p_Y^l(H_{\rm suffix}(X))-
                  p_Y^l(H_{\rm suffix}(X'))) A_X\big].          \tag{S4}
$$
The first factor apart from $1/2$ is $O(1)$ by the consecutive
ratios in (P2), since $l\alpha=o(1)$ with
$\alpha=C q s_* /(1+\log q)$. This step does not replace the
marginal law of the matched exteriors by its prefix law in the
baseline.

Apply (B1)–(B2) of [local](local.md) to the prefix readings
alone, with the reserve all unused labels. The one-coordinate
contraction of (P1) allows the extra denominator $1+\log q$
in (B2) for these densities. In detail, condition the pure
reference on the prefix, use $1+j/(V s_*)$ at support size $j$
for (B1)'s good histories and tensorize on the remaining bins.
The sum of squared level-$j$ coefficients per uniform $j$-subset
is $\le\alpha^j$ as in (P1), since $d-m+l\asymp V$. Hence
$E_S U_0[(p_T^l-1)^2]\le (1+\alpha)^l-1=O(l\alpha)$
with $U_0$ uniform on suffix strings and only the suffix design
averaged. Under the prefix law the $X$ histogram weighs
the absolute error of the $Y$ histogram by $p_X^l$.

First replace $p_X^l$ by one in this upper bound.
By Cauchy on the two deviations that costs $O(l\alpha)$.
To estimate the remaining $L^1$ error, the relative entropy
of **all** unused labels under the good $Y$ posterior against
product uniform is at most $C V s_*$, by Jensen and (B1).
The mean relative entropy on a random $l$-subset is therefore
$O(l s_*)$. To see this expand the subset entropy by the
chain rule in a fixed order. Each summand for a label present
is bounded by the full corresponding summand, since it
conditions on fewer predecessors and the reference is product.
Each is present with probability $l/(d-m+l)$. Pinsker and
Cauchy now cost $O(\sqrt{l s_*})$ in mean absolute error.
This absorbs $l\alpha$ since $a/2+b<1/2$.
Bad histories of either side cost $e^{-c V s_*}$ after
multiplication by $q^l$, by (B1) and (P1). This proves (S3)
even with arbitrary extra kernels. No averaging over a
changed gauge law occurs.

At $l=m_*$ the part of the posterior innovation with
$R=\beta^c$ costs $o(1)$ for every
$c<3/4-a/2$, uniformly over all prefixes in **matched
expectation**. In particular, for $a=1/4,b=1/8$ one can
erase the **entire** first mask in that part for any $c<5/8$.
This controls changes across the whole spectral trace,
including terms far from the sampled set.

### A measurable error budget for the larger changes

Bound the remaining cost in (S3) either by its signed value
in (S4) with $T_X$ or by the following actual matched tail
$$
        C l\log N\,
        \Pr_m\{\|U(X)-U(X')\|_{\rm AC}>R\}.                       \tag{S5}
$$
Here (S1) was applied with only $l$ links changed. An
$O((1+j)^\theta/(l\log N))$ tail, $\theta<1$, suffices for
this contribution. There is also a direct full-innovation
bound $C l\log N\sqrt{l s_*}$ by using (S3) with (S1).
For $l=m_*$ it grows as
$\beta^{1/4+3a/2+o(1)}$ even at $j=0$ as a bound.
None of these inequalities proves a uniform bound on the full
innovation there.

All formulas estimating the first **mean** carry over to
the CF/moments (M3) remaining score with vanishing extra
error. Indeed the field marginal in any matched law here has
density $\le N^{o(1)}$ relative to its own top law apart from
an exponentially small integrated exception. For the full
$X$ this follows after averaging designs by (P1) and the
pointwise bound $W_m\le(1+2\alpha)^m$ on the good count set.

For the posterior in (S2) use the ordinary-cell comparison
and the special-symbol estimate, applied also to the removed
positive score. For $X'$ bound the suffix multiplier by
$q^l=N^{o(1)}$, then use the prefix field bound, since a
refresh under the native posterior preserves its prefix law.
The same applies to $Y$. Thus (M3)'s polynomial saving survives.
For a radial split one can also use that radial truncation
in any norm is $2$-Lipschitz, by adding and subtracting the
same scalar multiple of the second vector and using the
reverse triangle inequality. Bound (S5) uses the full $U$.
A small expected removed part need not give the same
pointwise oscillation estimate for a new score.

These results control specific within-history terms.
The comparison of the two **posterior baselines** with their
exact matched weights remains necessary for this route.
Even an exact within-history erasure would not imply (T4).
The support obstruction (B7) shows a risk in replacing
the matched distribution of exterior information by its
unmatched distribution, independently of the innovation.
