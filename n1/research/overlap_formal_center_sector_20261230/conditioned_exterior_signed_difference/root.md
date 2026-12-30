# The signed exterior difference seen from an exact zero mode

Use the laws, normalizers and first observation length
$m=m_*$ of [README](README.md). Use $X$ for the minimal
field and $Y$ for the fixed signed protected field. Put
$\delta=1/100000$, $J=V\beta^{-4-\delta}$.
Every expectation with subscript $m$ is under the actual
normalized joint matching, **including** the matching bias
on the design. Write $\mathscr R$ for the target
$$
 \mathscr R=E_m\!\left[(Q_X U+v_{X,2})-(Q_Y U+v_{Y,2})\right].
$$
Each term uses its own masked exterior and CM/prediction
(S6). We use CM/pair (J5) only as an input
$$
 \|\mathscr R-E_m[U(X)-U(Y)]\|_{\rm AC}\le
          C \beta^{5a/2-5/4}(1+\log\beta)^{99/2}=o(1).              \tag{R1}
$$
Here $a$ in the exponent is the observation growth exponent.
This use integrates the **sum** of the posterior terms before
any spatial estimates. They cannot in general be separated.
All further tests on both fields are applied to the right
side of (R1) after the equality of integrated readings.
One cannot insert a test of $Y$ into an individual conditional
expectation over $X$ while assuming its previous formula.

## A charge and a marked site

For orientation, let $M$ be the equal mixture of the two
**matched marginals**. On it put $k=|\nu|/2=h,r$ respectively.
The right side reading of (R1) is
$-4\operatorname{Cov}_M(k,U)/(r-h)$, including both signs
if the minimal event has both. This follows by multiplying
out the two means. It is a covariance with the number of
index-forced skew pairs, irrespective of additional kernels.
The following variant uses a marked site and preserves the
actual joint design.

On $Y$ take the projection $P_0^+$ onto the kernel of the
original massless $D$ in the majority chirality, with $+$
here relative to the fixed sign of $\nu$. Put
$$
 \tau_Y(z)=\frac{\operatorname{tr}P_0^+(z,z)}
                    {\operatorname{Tr} P_0^+}.
$$
The denominator is at least $2r$ by the index identity.
This is a probability distribution on sites, with no
measurable choice of kernel basis. It averages over the whole
majority kernel in the presence of extra pairs. It is invariant
under gauge changes and site spin signs.

Use $P^-_T$ for the **chirality** projection opposite the
index sign on each field $T$, with fixed choice at zero. Set
$$
 B_T(x)=\min(xI,(I-D_T^*D_T/t^2)_+),\quad
 u_T(w,x)=\tfrac12\operatorname{tr}(P^-_T B_T(x))(w,w).
$$
Indeed $D^*D$ commutes with chirality and this half complex
trace counts one per quaternion line. In particular
$\sum_w u_T(w,\cdot)=U(T)$ by CE/defects (C1), retaining
**all** opposite-chirality zeros. Each score is increasing from
zero with AC norm its value at one. For an integer radius
$R\le N$ define
$$
 A_R(T;Y)=\sum_z \tau_Y(z)\sum_{w\in B_R(z)}u_T(w,\cdot),\qquad
 F_R=E_m[A_R(X;Y)-A_R(Y;Y)].                                      \tag{R2}
$$
The full difference is exactly $F_{2N}$, since the torus
diameter is $2N$. This convention extends (R2) to $2N$.
$F_R$ is a true part of the signed target. Its two terms
have the same random origin in the protected field.


## How much of the first matched difference can be bounded

Let $R_0=\lfloor\beta\rfloor$. For every design-independent,
measurable choice of subsets $C_z(Y)\subset B_{R_0}(z)$
the whole **cross** term with those sets has norm
$o(\beta^{-\delta})$. For the **same-field** term on
$B_{R_0}$ consider, for every fixed $H\ge1$, the smaller region
$$
 \mathcal C_z(Y)=B_{R_z}(z)\ \cup\
 \{w\in B_{R_0}(z):\tau_Y(B_{R_0}(w))\le H/J\},
\quad
 R_z=\max\big(\{0\}\cup
   \{1\le R\le R_0:\mathcal E_R(z)\le H\}\big),                       \tag{R3}
$$
with energy from [ball](ball.md) in field $Y$.
For zero radius use the singleton. The signed contribution
of these sets in (R2) is bounded by $C(1+H)$ in AC norm.
The nonlocal kernel information in the second set of (R3)
is taken on the *actual* field. No delocalization assumption
is needed. In particular the allowed mass of an individual
ball is of order $\beta^{4+\delta}/V$, larger than that
of a uniformly distributed origin by a growing factor.

For the proof use CM/probes (P1). Conditional on the fields
the design-averaged multiplier is
$W_m=q^m\binom{K}{m}/\binom{d}{m}$, with $K$ the count of
agreements and $d=V/8$. Put
$\alpha=C q s_* /(1+\log q)$, $s_*=(1+\log\beta)^{33}\beta^{-3/2}$.
At $m=m_*$, $m\alpha=o(1)$ and
$$
  W_m/P(m)=1+O(m\alpha)\qquad \text{if } |qK/d-1|\le2\alpha .
$$
Indeed each falling factor differs from one by
$O(\alpha+mq/d)$, and (P1) controls $P(m)$.

The complementary event costs $C V e^{-cN}$ in all means
here, under both the matched and independent laws by (P1).
The pressure input CE/defects (C4) as used in CM/coarse (E4)
gives $E_0 U(T,1)=o(J)$ on either side. Each counted height
$\le t$ gains at least $\exp(c\log N)$ in the comparison
floor ratio, whose log expectation is $o(J\log N)$.
The same estimate holds for $E_m$ by the displayed bound.

The minimal law is translation invariant on the entire
index event. A translation of $B$ changes it by a coboundary,
removed by link-center lifts. Moving any of the four translated
AP seams back is site-sign conjugation. All traces and the
minimal index selector are transported. Thus
$E_0 u_X(w,\cdot)=E_0 U(X)/V$ for every $w$. No translation
assumption is made on the protected removals. Before matching
$X$ is independent of the chosen origin and sets in $Y$.
Consequently, for all $1\le R\le 2N$, writing $b_R=|B_R|$,
$$
 \left\|E_m A_R(X;Y)-\frac{b_R}{V}E_m U(X)\right\|_{\rm AC}
 \le C m\alpha\,\frac{b_R}{V}E_0 U(X,1)+C V e^{-cN}.              \tag{R4}
$$
Indeed compare the two positive terms to their pre-match
values using the same bounded density **error** and endpoint
control in the AC norm. In particular the right side tends to
zero even for $R\le\beta^{11/8-(a+b)/4}$ by the extra
$\beta^{-\delta}$ saving. At $R_0$ the cross term itself costs
$o(\beta^{-\delta})$, also for the smaller sets by positivity.
This estimate pays the effect of matching on this part.
Applying the same relative error to a full-volume term could
lose a factor of order $J$.


For the first set in (R3), (L1) applied at $t$ gives a
fieldwise $C(1+H)$ at each $z$ since $R_0t=o(1)$.
Then sum against $\tau_Y$. For the second set, reverse
the summations. Its cost is at most $(H/J) E_m U(Y,1)=o(1)$.
This proves the signed assertion for (R3).

## A remaining local cost and a long-distance test

Define $L_0(w)=\tau_Y(B_{R_0}(w))$ and
$M_z=\max_{w\in B_{R_0}(z)} L_0(w)$. On each protected
field form the two nonnegative quantities
$$
 \begin{split}
 A_H&=\sum_z\tau_Y(z)\mathbf1_{\{\mathcal E_{R_0}(z)>H,\ M_z>H/J\}}
                        (1+\mathcal E_{R_0}(z)),\\
 B_H&=\sum_{w:\,L_0(w)>H/J} L_0(w)\,u_Y(w,1).
 \end{split}
$$
The same-field contribution missed in (R3) is bounded by
$C E_m\min(A_H,B_H)$, by applying (L1) at each remaining
origin, or reversing the sums, **before** integration.
For example
$$
 E_m B_H\le C R_0^4\Pr_m\{\max_w L_0(w)>H/J\}
$$
since each site cap is three. One may instead take the
minimum with $C R_0^4$ inside the expectation of the first
bound. In this way extremely rare cases are charged with their
actual maximal possible contribution. An order-one control
of $E_m\min(A_H,B_H)$ is sufficient for a bounded local
part. It is **not** inferred from a global pressure bound
or an unweighted distribution of plaquettes. An origin
sampled from $\tau_Y$ can favor curvature concentrations.
Independently, the positive part of the derivative of $F_{R_0}$
integrates to $o(\beta^{-\delta})$ by (R4) without any extra
hypothesis.


For clarity a separate, testable sufficient input for the
rest uses disjoint annuli of doubling radii $R$ starting at
$R_0$ and stopping at diameter. Set $D_R(z)=B_{\min(2R,2N)}(z)
\setminus B_R(z)$. For almost every $x$ put
$$
 p_T(R,x)=E_m\sum_z\tau_Y(z)\sum_{w\in D_R(z)}u'_T(w,x).
$$
These are positive mixed **two-site** densities, with
off-diagonal versus same-field readings. The following
distortion bound on these tables would suffice together
with the local input above, for some fixed $\epsilon>0$,
$$
 \int_0^1\frac{(p_X-p_Y)^2}{p_X+p_Y}\,dx
 \le C\,\frac{[(R_0/R)^\epsilon+(R/N)^\epsilon]^2}
                  {1+R^4\beta^{-4-\delta}}.                       \tag{R5}
$$
Take $0/0=0$. If the integral of $p_Y$ exceeds twice that
of $p_X$, the left side is at least one ninth the total
mass by Cauchy. Otherwise the mass is at most three times
the cross mass. By (R4) this last quantity is
$O(1+R^4\beta^{-4-\delta})$. Thus in either case Cauchy
gives an AC cost $O((R_0/R)^\epsilon+(R/N)^\epsilon)$,
summable without a logarithmic loss. This test measures
relative square error and allows cancellations over origins
and positions inside each annulus. It is stronger than the
single signed first-node bound. It is open, as is the
high-energy localized term. The local contribution and
cross estimates proved here require neither test.
