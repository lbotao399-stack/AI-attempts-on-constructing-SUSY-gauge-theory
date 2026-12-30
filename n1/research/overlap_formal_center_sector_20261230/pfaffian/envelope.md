# A sharp test for the low ordinary list and a failed positive-mass bound

Use the notation and assumptions of [degree.md](degree.md). In this note
$\sigma_j$ lists the $K=6N^4$ singular values **once per skew pair**.
All identities refer to the original adjoint overlap. The spectral mark,
variation and physical tags are those of
[F §4, lines 307–396](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L307-L396).
In particular a massless coefficient is always undivided before gauge
integration. The following estimates retain the zero slots.

## 1. Reduce the enlarged row problem to one explicit scalar

At fixed links choose $0<w<1$. Let $l$ count the pairs with
$\sigma_j\le w$ in increasing order. Retain just the ordinary lists made
of these pairs, **including** the empty list. With the factors $\sqrt a$
already in the rows, suppose the sum of tag radii times the norms of
their low projections is at most $b$. Write
$$
 H_r=\prod_{j>r}\sigma_j,\qquad
 E(b)=\max_{0\le r\le l} H_r\left(\frac{b}{2r}\right)^{2r},
$$
with multiplier one at $r=0$. The supremum $M(b)$ of the retained
ordinary variation over all finite fine rows in this ball satisfies
$$
 E(b)\le M(b)\le\sum_{r=0}^{l}\frac{H_r b^{2r}}{(2r)!}
 \le \frac43 E(2e b).                                             \tag{5}
$$
For the upper bound apply (1a) of [degree.md](degree.md) to the low
columns alone, then Hadamard and sum over tags. The last estimate
follows from $(2r)!\ge(2r/e)^{2r}$ and the geometric series with ratio
$1/4$. For the lower bound select the first $r$ pairs in a skew frame.
Take the $2r$ coordinate rows dual to these columns, with equal weighted
norm $b/(2r)$. Only the chosen minor contributes in top source degree,
including when an eigenspace straddles the selected pairs. This is a
bound on the grouped variation as well. For $r=0$ just use the vacuum.
The lower bound concerns arbitrary fine rows. It need not be attained
by a physical clover or polar column.

Together with a measurable skew frame on multiplicity strata (the
construction of [A, lines 33–87](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_clover_bands_dec23.md#L33-L87)),
this gives a necessary and sufficient uniform integral test for the
enlarged family allowing link-dependent rows. More precisely, integrate
the pointwise supremum on any specified event and divide by $z_h$.
Uniform boundedness for every fixed multiple of $b$ is equivalent to
that of the same integral with $E$ in place of $M$. Measurability of
$M$ follows by taking the supremum over finite rational complex
coefficient arrays in the low frame, absorbing radii into the rows
and approaching the boundary from inside. The lower construction can
also use fixed radii at each finite lattice by allowing finitely many
disjoint tag groups, or one can simply integrate (5).

On the good event of F (21) use
$w=a\beta^{-1/40}$, $\delta=\beta^{-1/60}$ and
$b=C_{\mathcal K} R\sqrt a\,\delta$, for fixed compact support $\mathcal K$ and total tag budget $R$.
The mixed exponential has bounded variation there by the row bounds.
Under the hypotheses of F (20)–(21), including its exceptional-set
estimate, uniform control of $\int_{F^c} E(2eb)\,d\mu_B/z_h$ therefore
**suffices** for the full absolute norm in (20). This projected scalar
estimate is open. No converse for the physical labels is used.

## 2. A physical sea-mass surrogate necessarily loses uniformity

A seemingly useful relaxation is
$$
 H_r\le t^{-r}\prod_{j=1}^K\max(t,\sigma_j)\le t^{-r}p(t),
 \quad 0<t\le1.
$$
Indeed each massive singular value is
$\sqrt{t^2+(1-t^2)\sigma_j^2}$. Extending the resulting series in
(5) gives $p(t)\cosh(b/\sqrt t)$. We prove a lower bound on this
**majorant** which persists even with pointwise optimization of $t$.
It does not apply to the clipped product in the middle.

Let $M_0=12N^4$, with even $N\ge4$. Use the shifts and Wilson
polynomial of [the donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L22-L48).
With $P_i^\pm=(1\pm\gamma_i)/2$,
$$
 H_0=3I-\sum_i(P_i^-T_i+P_i^+T_i^*),\qquad \|H_0\|\le7 .
$$
Each summand is unitary because the signs, color transports and shifts
commute with the spin projections. The eight signed shifts to distinct
nearest neighbors have disjoint matrix blocks at $N\ge4$. Thus
$\|H_0-H_0^*\|_F^2=8M_0$ by summing the squared Frobenius norms of
$\pm\gamma_iT_i^{\pm1}$. This is why we exclude $N=2$ here.
Write $H_0=U|H_0|$ with $U=2D-I$ by the Wilson gap. Subtracting
$|H_0|$ from both terms gives
$\|H_0-H_0^*\|_F\le14\|U-I\|_F$. Consequently
$$
 \operatorname{Tr}(I-D^*D)=\tfrac14\|U-I\|_F^2\ge M_0/98 .
$$
On $s=h$ the trace equals $2h+4\sum_i(1-u_i)$ in the notation of
[degree.md](degree.md). By concavity of log,
$\log(1+t^2(1-u_i)/u_i)\ge t^2\log(1/u_i)\ge t^2(1-u_i)$.
Thus on **every** supported field
$$
 p(t)\ge t^h c_h\exp\{t^2(M_0/98-2h)/4\},\qquad
 c_{h+2}\ge c_h (M_0/98-2h)/4.                                  \tag{6}
$$
The second claim follows by expanding one quartet at a time. On
$s>h$ both right sides vanish. Integration gives the same inequalities
for $Z(t)$ and its corresponding coefficients. This argument is
independent of the gauge coupling, external class and link lift.

For $b>0$, set $x=b/\sqrt t$ and $V=N^4$. The logarithm of
$t^h e^{t^2(M_0/98-2h)/4}\cosh x$ is at least
$$
 2h\log b-C+c V b^4/x^4+x/2\ \ge\ 2h\log b-C+c'(Vb^4)^{1/5}
$$
with absolute positive constants, using $x-2h\log x\ge x/2-C'$.
Here $(M_0/98-2h)/4\ge V/40$ for $N\ge4$.
For $b$ a fixed positive multiple of $\sqrt a\,\delta$ and fixed
physical side $aN$, $Vb^4$ grows as $N^2\beta^{-1/15}$ times a
fixed constant. For $\beta\asymp\log N$ this growth beats the logarithmic
loss from $b$. Hence even the integral of the pointwise infimum of
$p(t)\cosh(b/\sqrt t)$ divided by $z_h$ diverges when $z_h>0$ at
these cutoffs. The same is true on any events retaining a fixed positive
fraction of $c_h\,d\mu_B$. This rules out uniformity for this specific
full-mass, infinite-series relaxation. It leaves (5), estimates using
low modes alone and the actual physical variations undecided.
