# Two admissible continuous tests on the original lattice

The profile is sufficient in
[the ordered comparison](../mass_gap_u04_actual_ward_gram_20261230/WardGramCells.lean).
Failure of that profile by itself would say nothing about
whether all the reads in its conclusion stay bounded.
We give a direct witness in the stated class of **all-link**
continuous tests. This section uses the actual U01 field
order, original vacuum and full $a^4$ in each physical
squared length.

## 1. The finite assertion

Take $a,t>0$, $n$ positive even and $0\le m\le1$.
Suppose [ready](Quota.lean) holds for some $k\ge1$.
In particular the original vacuum is positive, and an
event $V$ with $\pi_m(V)\ge1/2$ has at least $2k$ native
modes below or at $b$ on its admitted part, where
$4(m^2+b^2)\le t^2$. Then there is a continuous pair
$f(U)=(f_1(U),f_2(U))$ such that on **every** configuration

$$
        a^4\sum_l |f_i(U)(l)|^2\le 1
        \quad (i=1,2)
$$

and

$$
 \left|\frac{\int g_\beta(U)
   W(A_m(U),a^2\sqrt a\, f(U))\,dU}
   {\int g_\beta(U)\operatorname{Pf} A_m(U)\,dU}\right|
                    \ge \frac a{8t}.                               \tag{1}
$$

[Conclusion](Conclusion.lean) states both the finite theorem
and an eventual statement for arbitrary fixed target bound
when $a/t\to\infty$. The two tests may vary with the cutoff.

## 2. A continuous search with a uniform bound

Put $u=t/2$ and use the continuous U01 Majorana extension
$M$ in slot coordinates. On the admitted support this
agrees with the actual matrix. We construct a continuous
row $z=z(U)$ with

$$
 \|z\|_2\le1,\qquad\|zM\|_2\le u,\qquad
 \int g_\beta|\operatorname{Pf} A_m|\,\|z\|_2^2\,dU
       \ge Z_0/16 .                                                 \tag{2}
$$

The slot permutation does not change these norms.
By [Direction](Direction.lean) and [SmallRow](SmallRow.lean),
a unit column $v$ of the energy frame with $c_i\le b$
has $\|v^T M\|_2^2=m^2+(1-m^2)c_i^2\le u^2$ by skewness.
In particular the row $3v^T/4$ solves the strict test

$$
             e(w)=\min(\|w\|_2-1/2,1-\|w\|_2,u-\|wM\|_2)>0 .
$$

There is no continuity assumption on this column.

Fix any dense sequence of rows $(w_i)_{i\ge0}$. In a search
of depth $j$ take the first $j$ terms. Start at the end
with output zero and process $i=j-1,\ldots,0$ by replacing
the current output $y$ with
$\alpha_i w_i+(1-\alpha_i)y$, where
$\alpha_i=\max(0,\min(1,(j-i)e(w_i)))$.
[Candidate](Candidate.lean) and [Selection](Selection.lean)
show that every output is continuous in $M$ and satisfies
both non-strict upper bounds. Indeed a candidate can enter
only with positive merit, and both constraints are convex.

By [Found](Found.lean), for fixed $M$ the result stabilizes
at the first strictly successful row, or at zero if there
is no success. Strict feasibility implies success by density.
With $w(U)=g_\beta|\operatorname{Pf} A_m|$, the sequence
$w\|z_j\|_2^2$ is dominated by the integrable $w$ and
its pointwise limit dominates $\mathbf1_V w/4$. Hence one
**finite depth** gives at least $\int_V w/8$. This proves
(2) by [Capture](Capture.lean) and [Gain](Gain.lean).
Taking a pointwise supremum of signed expectations would
not justify this conclusion.

## 3. Contact and normalization

Use the two actual smeared rows, in this order,

$$
      F_1=\sqrt a\,\bar z,\qquad F_2=(\sqrt a/u)\,z M .
$$

Each has counting length at most $\sqrt a$. Calibrate
$f_i=F_i/(a^2\sqrt a)$ so the physical length is at most
one. The ordered [contact](../mass_gap_u02_finite_measure_20261228/PhysicalContact.lean)
at empty preceding word gives on the admitted support

$$
 W(A_m,F)=\frac a u\,(z\cdot\bar z)\operatorname{Pf} A_m
         =\frac a u \|z\|_2^2\operatorname{Pf} A_m .
$$

The product is bilinear in the inserted rows. The
conjugation is part of the choice of the **first** row.
No inverse and no division by a pointwise Pfaffian occur.
At a zero Pfaffian the contact and the right side both
vanish. Off the support both weighted sides are zero.
Thus [Readout](Readout.lean), [Physical](Physical.lean)
and [Normalize](Normalize.lean) identify the normalized
expectation with the real number $(a/u)\int w\|z\|^2/Z_0$.
Equation (2) now gives (1). The two-row left source sign
would change the sign of the answer, preserving its modulus.

## 4. Scope

Apply [Growth](growth.md) with
$0<\gamma<\lambda<1$, $b=q x^\gamma$, $t=q x^\lambda$,
$q=a/x$. Eventually (1) gives at least $x^{1-\lambda}/8$
at both $m=0$ and $m=a\rho$ and throughout the interval.
This contradicts a cutoff-independent output bound for
**all** continuous physical row arrays even with two
allowed rows and a fixed physical period. It also gives
a second obstruction to using a fixed per-cell profile
at $a$ with that row class.

These tests read a global low direction and use an exact
equation contact. They obey the length and continuity
conditions in the ordered comparison. They are not
fixed local smears, prescribed renormalized composite
fields, or disjointly supported measurements. No lower
bound on a separated chiral pair, physical supercurrent
or residual Ward violation is inferred. The
[fixed-degree optimum](optimal.md) describes what the
all-link quantifier actually costs.
