# The physical scales of all nonzero lifting pairs on one trajectory

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Here we keep **one** common schedule,
one AP prescription and one limiting physical charge. Use the
filtered field identification of
[First §2](../overlap_adjoint_20261205/reduced_differential_20261228/First.md),
with its analytic hypotheses and the centered local fields.
We show that the normalized charge has a separate exponential
rate for every actual nonzero page, including multiplicities.
This argument neither computes perturbative coefficients nor
uses the formal instanton measure. It needs the physical
charge on the chosen cut, measured before canceling any pairs.

## 1. Which inverse coupling?

Write $M=a_0/a_l$ on interior levels $l$, with $a_0=1$ in
these equations. In the ordered limits at fixed $l$ let
$\beta_l$ denote the **fitted** coupling coefficient. By
[Stationary history (1)](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
and [Integration §4](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md),
\[
 \begin{split}
    x_l&=x+\frac{11}{3\pi^2}\log M,\\
    c_l&=x+\frac{3}{\pi^2}\log M+O(1+(\log x_l)^{1/100}),\\
    \beta_l&=c_l+O\big(x_l/(1+\log x_l)^{30}\big).
 \end{split}                                                        \tag{1}
\]
In particular $\beta_l/\log M\to 3/\pi^2$. The first line
is the schedule for estimates. Substituting it for the last
line would give a different exponential rate. Keep the
selected cutoff and period limits before $l\to\infty$.

## 2. Separating powers from the field comparison

On a fixed finite cut choose bases of the physical filtration
and of the corresponding thin spaces adapted to engineering
dimension $w$ including test derivatives, and to the compact
actions of First §2. Let $\mathcal D_M$ on physical coordinates
be diagonal, $M^{4-w}$ on the $w$-graded basis vectors.
For the actual normalized field change $I_l$ of that section,
\[
          I_l=\mathcal D_M A_l,\qquad
          \|A_l\|+\|A_l^{-1}\|=M^{o(1)} .                            \tag{2}
\]
The notation here allows fixed factors and bounds by
$C_\epsilon M^\epsilon$ for every $\epsilon>0$.

We give the details because a fixed loss $M^{1/100}$ in a
condition number would leave an interval of exponents.
Use [Columns (5)–(10)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
before the field quotient. For the step $s+1\to s$ on a
column of combined degree $v=w+|\gamma|$, the forward
matrix $\mathcal M_s$ has only output degrees $u\le v$
and norm on that column bounded by $C_j L^{-v}$.
Indeed the column factor in (6) is
$L^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}$
and $\rho_s=b_s^2 a_s$ with bounded neighboring width
ratio. Use the pre-ratio bounds there on the remaining
matrix and its inverse. On the degree $v$ diagonal the
inverse block costs $C_j L^v$. Here $j=J_{s+1}$ and
$L=L(j)$. Use the allowed simultaneous choice in the
proof of Columns (10), taking $L(j)^{1/(100j)}$ above
these fixed order bounds, including any fixed finite
block norm factors. Equivalently it suffices that the
products of the stripped step bounds are $M^{o(1)}$.
For the stated choice this follows by taking logs,
splitting off a fixed initial part and using $J_s\to\infty$.

The step in $\mathcal L_{l,r}^{-1}$ in the direction from
$l$ back to the fixed common reference $r$ is
$L^4\mathcal M_s$. On row $u$ remove the factor
$L^{4-u}$. The cost left on column $v$ is
$C_j L^{u-v}\le C_j$. In composing steps move each finer
diagonal to the left of the preceding triangular factors.
Conjugation by the finer diagonal with its inverse on the
left costs at most one entrywise, again by $u\le v$.
One can use absolute row sums at every step. Thus the
entire product with the powers removed on the left has
subpower norm. Its diagonal blocks have inverse of
subpower norm by the diagonal estimate. Triangular
inversion now preserves the subpower bound, with at
most the fixed number of strict changes of degree.
The two fixed reference factors and the endpoint
conversion of profile units by powers of $b_l$ have
the same bound.

By [Short, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md),
$E_l$ and its inverse cost $P_l^C=M^{o(1)}$.
Use $I_l=a_r^{-4}\mathcal L_{l,r}^{-1}E_l$.
On the quotient, to bound the forward map take the
bounded free complement of First and project in physical
coordinates. The fixed projection is filtered, so after
conjugation by $\mathcal D_M$ with inverse on the left
it stays bounded. For the inverse take fixed filtered
physical lifts and project in thin coordinates along the
moving nulls. The latter projections are bounded by
convergence of the null spaces on the cut. The fixed
lifts conjugate in the same way. Finally the compact
intertwiner of First and its inverse tend to one in
thin coordinates. This proves (2), also on each
charge and weight block. It holds in any fixed
filtered physical bases, since a fixed filtered change
and its inverse have the same bounded conjugations.

## 3. Singular values of the full physical charge

On a cut by $w+n$ use one of the four reflected or
unreflected components $q$ with its own weight axis,
so $q$ lowers $n$ by $1/2$. Consider one map from a
specified weight, residual charge and opposite spin to
the required target. In compatible thin coordinates set
\[
                     d_l=u_l M^{-1/2}I_l^{-1}qI_l ,
                              \qquad |u_l|=1 .
\]
Use [Lift ranks §3](lift-ranks.md) for the simultaneous
filtered pair decomposition of the fixed map. Denote
the source and target dimensions of a pair by $a,b$
and its drop by $\Delta=a+1/2-b$. List all such drops
in increasing order with multiplicity, $\Delta_1,\ldots,\Delta_k$.

**Theorem.** The decreasing positive singular values satisfy
\[
        \sigma_j(d_l)=M^{-\Delta_j+o(1)},\qquad
              \lim_l\frac{-\log\sigma_j(d_l)}{\beta_l}
                               =\frac{\pi^2}{3}\Delta_j .           \tag{3}
\]
Other singular values are exactly zero. The allowed positive
drops are $6s$, giving the rates $2\pi^2 s$.

Indeed choose the fixed paired bases in (2) on source
and target. The middle matrix
$M^{-1/2}\mathcal D_M^{-1}q\mathcal D_M$
is a partial permutation with entries
$M^{-1/2+b-a}$. Multiplication on both sides by the
remaining matrices preserves rank. The $j$-th singular
value of a product is at most that of its middle factor
times the two outside norms, by best approximation by
rank less than $j$. Apply the same inequality in reverse
with both inverses. Equation (2) proves the first estimate
and (1) gives the second. This uses no lower bound
on a pivot of a particular cancellation algorithm.

For completeness, after the homogeneous free pairs
are canceled the allowed labels have
$2n=N-r,\ w=N+r/2$ and reflected charge $-r$ modulo four
by First (1). A surviving elementary pair obeys
$r'=r+1-4s$, $N'=N-4s$, hence $\Delta=6s$.
The removed free pairs are diagonal. The near-identity
filtered equivalence in First is enough for this counting
argument, since an isomorphism of filtered complexes
preserves the rank differences in Lift ranks (4).
The reflected calculation gives the same absolute values
of the exponents. In the convention $\beta=4/g^2$
the first positive exponential is $\exp(-8\pi^2/g^2)$.
This is the scale of a **nonzero** rank contribution,
with a subexponential factor left open. It does not say
that a raw matrix entry at that scale is a pure one-charge
sector, or that a particular rank is positive.

## 4. A count on one matrix, with a measurement error bound

Fix a source cutoff $w\le A$ in the block of §3 and the
compatible target cut $w\le A+1/2$. Use an orthonormal
basis in fixed thin coordinates on each. For real
$\alpha>0$ put
\[
       T_l(A,\alpha)=
       \operatorname{tr}\left[
           1-\big(1+M^{2\alpha}d_l^*d_l\big)^{-1}\right].          \tag{4}
\]
This trace is a rational operation on the real and imaginary
entries for integer $2\alpha$ and rational $M$. It uses the
adjoint of the matrix in its chosen finite coordinates,
not the Hilbert adjoint of an unbounded charge. By (3)
when $\alpha$ differs from every drop the limit is the
number of drops strictly below $\alpha$. Its error is
$O(M^{-2\delta+o(1)})$ for $\delta$ the distance to the
allowed set $\{0,6,12,\ldots\}$. This follows from
$y^2/(1+y^2)$ evaluated at $y=M^\alpha\sigma$.

For $s\ge1$ take the difference at $6s+3$ and $6s-3$
to count exactly the pairs of order $s$. Subtract the
corresponding difference for the preceding source cut
$A-1$ to count just those **starting** at dimension $A$.
Indeed the paired bases restrict to smaller source cuts,
and all their targets still fit there. The target is
forced to have dimension $A+1/2-6s$. The two-sided
trace count changes by at most
\[
       k_{\rm src}\,(M^{6s+3}+M^{6s-3})\,\varepsilon_l
\]
for a matrix error in norm at most $\varepsilon_l$ on
that cut, with $k_{\rm src}$ its dimension. This uses
the singular value perturbation bound and the derivative
of $y^2/(1+y^2)$ of modulus at most one. Add the cost for
the smaller cut too. The offset three can be replaced by
any fixed $0<\delta<3$ for a weaker required precision
$o(M^{-6s-\delta})$ at the price of slower separation.
There is no rate here on the measured matrix errors.
Small differences cannot be rounded without controlling
both the errors and the true finite-$l$ bias.

For the three scalar arrows of [Three readings](three-readings.md),
use $s=1$ with the $(n,c,A)$ choices
$(5/2,3,25/2),(9/2,3,33/2),(9/2,1,39/2)$ in reflected
charge. The three resulting integers are the same as
the corresponding ranks in Lift ranks, without evaluating
an exterior-normalized tiny entry. In the scalar test
$B_l=k_l D_l$ of Three readings (7) the nonzero case
also has
\[
                  \lim_l-\beta_l^{-1}\log |B_l|=2\pi^2 .
\]
Indeed the factors $c_u,c_w$ of (8) there and their
inverses are subpower by (2) on the individual graded
spaces and the bounded section and retraction there.
The denominator tends to four. This statement refers
to the signed **difference** of the readings, with the
same subtraction on both terms.

## 5. A mass mark on these same levels

Fix the physical $S$ of [Weight four](weight-four.md)
in the one limiting theory of §1, with $\xi\ne0$.
At dimension three there are no lower charged labels.
In the adapted thin coordinates choose
$v_l=I_l^{-1}S/\|I_l^{-1}S\|$ with the phase of that
vector unchanged. Insert $I_l v_l$ on each of two
unnormalized shapes $f(M\cdot)$ and $g(M\cdot)$ of
unit integral in the shape variables and disjoint supports.
In these thin units the measured pair is exactly
\[
           \Xi_l=M^{-8}\|I_l^{-1}S\|^{-2}\xi
                          = M^{-6+o(1)}\xi .                        \tag{5}
\]
Indeed each profile integral gives $M^{-4}$, and (2)
on the dimension-three space gives
$\|I_l^{-1}S\|=M^{-1+o(1)}$. Thus the logarithmic rate
of $|\Xi_l|$ is the same as that of a nonzero first lift.
No comparison of two different schedules at varying $x$
is made. This conclusion differs in quantifiers from
[the terminal lower bound](action-rate.md), which is
in the units of the terminal mass of each chosen schedule.

Assuming the physical square homotopy and the low class
table of Weight four, the first arrow is nonzero whenever
$\xi\ne0$. In the physical secondary basis it has
coefficient $-\xi$. Neither this nor (5) identifies the
source normalization of a separately specified polynomial.
For any $s$ the count (4) measures a multiplicity. It does
not recover a phase. To obtain the actual map one still
needs the calibrated charge columns or an identity fixing
them.

[Exact rational tests](test_np_scales.py) include nonorthogonal
changes of both bases, zero directions, repeated rates,
nested cuts and measurement errors. They are finite algebra
tests, without physical correlation data.
