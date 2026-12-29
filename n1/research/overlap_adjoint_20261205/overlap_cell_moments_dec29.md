# The cell test in the original signed vacuum units

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input a2f5e495](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

Use [Cell means (1)–(6)](overlap_cell_inverse_dec29.md)
on the candidate interval of [Interval (1)–(2)](overlap_window_interval_dec28.md).
Adopt [Probe (1)–(4)](overlap_window_probe_dec28.md) and
[Measured (1)](overlap_window_measured_dec28.md) with their full
analytic hypotheses, including
[November §§7–16 and 118–120](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Use the selected fixed period $d$, fixed observing level $s$,
original common massless trajectory and fixed terminal plateau.
Write $a=a_N$, $B=B_{s,N}$, and use $P_N$ for a polynomial cost
in $1+N$, allowed to change. A rapid bound $\varepsilon_N$ is
bounded by $C_j(1+N)^{-j}$ for every fixed $j>0$.

For a displayed ordered list $I$, let $\mathcal W_s(I)$ be its
whole centered exterior coefficient, with **all subsets of the
original output** $B$ remaining, and put
$P=P_s(\varnothing)=\|\mathcal W_s(\varnothing)\|$.
Here and below $[Y]=\mathcal Z^{-1}\int Y\,d\mu$ uses the
original gauge and history integration before the vacuum
Pfaffian $p_0$ and just the original divisor $\mathcal Z$.
Thus $0\le p_0\le P$, $[p_0]=1$ and $[P]\le C$.
There is no bound assumed on $[1]$.

## 1. Choice of measurement and estimates

Take each chiral ordinary row $w$ from $B$, its bounded
lower substitutions or the measured rows of Measured §1.
The latter are the actual microscopic parts after keeping the
independent births separate. In particular $\|w\|\le\sqrt a P_N$
on every draw. Fix the unit budgets in those results.
One may take integers $M=M_N\ge64$ with
$$
    aM\le\varepsilon_N,\qquad
    \log(1/(aM))=o(N)                                               \tag{1}
$$
such that the **same** $T_M$ of Cell means (5) satisfies,
for any fixed $p\ge1$,
$$
 \begin{aligned}
  \left[P\left(\frac{\|T_M(w)\|}{\sqrt a}\right)^p\right]
      &\le C_p(1+N)^{-p\delta/2}+\varepsilon_N,\\
  \sqrt a\,\|(w-T_M(w))K\|&\le\varepsilon_N
                       \qquad\text{on every draw}.                 \tag{2}
 \end{aligned}
$$
Here $\delta>0$ is from Interval (2). Drop the first term
in the first line for a measured row. More precisely on every
draw $\|T_M(w)\|/\sqrt a$ is bounded above by
$C(1+N)^{-\delta/2}$ plus a nonnegative polynomially bounded
error with rapid $P$-weighted integral. For a measured row the
first summand can be set to zero. The estimates hold with the
kernel included in the first line. The matrices in (5) use only
the original links, the fixed tree and the chosen integers.
The assignment of $w$ uses the original measurements.

In particular this gives the two conditions of
[Rows (1)–(4)](overlap_window_rows_dec28.md) for a retained list.
For the first one use $p=2$ and $p_0\le P$.
For the second use its permitted left side of (1) and
$q/a\le P_N$ in the notation there, with the pointwise
second line of (2). This suffices even after the polynomial
cost $(R_N(B)+R_N(T_M))/\sqrt q$. The following calculation
uses the full retained coefficient to go beyond that test.

## 2. Recovering the low part of the original rows

Write $w=w'+f$. Here $w'$ is the **earlier** comparison
of Interval (2), with its lower substitution when needed.
For the measured row put $w'=0$. Thus
$$
 \|w'\|\le C\sqrt a(1+N)^{-\delta/2},\quad
 \|f\|\le\sqrt a P_N,\quad
 \left[\|\mathcal W_s(f)\|+
       \sqrt a\left(\sum_{\substack{i\\\mathrm{fine\ coordinates}}}
                   \|\mathcal W_s(f,i)\|^2\right)^{1/2}\right]
         \le\varepsilon_N .                                        \tag{3}
$$
These are exactly Interval, Probe and Measured. No filtered
$w'$ coefficient is assumed to agree with a filtered $w$.

For $0<z\le1/2$ let $E$ project onto the positive heights
at most $z$. Use [Edges (2)](overlap_window_edges_dec28.md)
with the last slot running over the fine coordinates projected
by $E|D|/z$. This is a contraction. Move the terms with a
retained partner to the other side. The direct term has
joint Hilbert norm $P\|f K E|D|/z\|$, since $C$ in Edges
is unitary and transposes the projectors. Each remaining
incidence is exterior multiplication by a one-form of
retained rows paired with the last slot. Its squared norm
summed over the last coordinate is bounded by
$\|B\|_{\rm HS}^2/z^2$ since $c\|K E_c\|\le1$.
Here HS denotes the counting Hilbert–Schmidt norm.
As $c\|K v\|=\sqrt{1-c^2}\|v\|$ on a positive height $c$,
$$
 \frac{\sqrt3}{2} P\|f E\|
 \le z\left(\sum_{\substack{i\\\mathrm{fine\ coordinates}}}
                   \|\mathcal W_s(f,i)\|^2\right)^{1/2}
                  +\|B\|_{\rm HS}\|\mathcal W_s(f)\| .             \tag{4}
$$
No loss depending on the count or separation of positive heights
occurs. The indicated choice of last row also works when $f$
itself has a kernel component.

For zero there is another exact identity. Take one unit column
$v$ of the kernel. The compulsory top form of
[Edges §1](overlap_window_edges_dec28.md) has the factor
with components given by evaluating the rows on $v$.
One can choose $v$ first in an orthonormal basis of the kernel,
since the change on the whole top is a phase. Wedge this
factor once more into the array on the extra row $f$ and the
retained coordinates. The result is zero. Taking the component
with the extra row yields, up to the common exterior sign,
$$
     (fv)\mathcal W_s(\varnothing)
            =(Bv)\wedge\mathcal W_s(f).
$$
The right norm is at most $\|Bv\|\|\mathcal W_s(f)\|$.
Square and sum on an orthonormal basis of the entire kernel.
This proves
$$
                 P\|fE_0\|\le\|B E_0\|_{\rm HS}\|\mathcal W_s(f)\|. \tag{5}
$$
It also holds for empty or deficient retained restrictions.
Neither (4) nor (5) divides by a realized coefficient.

## 3. A common choice of $M$

For a fixed integer $k\ge1$ take
$M=\lfloor 1/(a(1+N)^k)\rfloor$ and $z=4/M$.
These are in the required ranges for all sufficiently large
candidates. Apply (3)–(5) and the tail estimate in Cell means
(3) beyond $z$. Since $z/a\le 8(1+N)^k$ for these candidates,
$$
 \left[P\frac{\|f g_M\|}{\sqrt a}\right]
      \le C\big(z/a+P_N\big)\varepsilon_N+
                                 C P_N 4^{-r}.                     \tag{6}
$$
The right side is rapid at fixed $k$.
At step $j$ of the following choice, take the onset for $k=j$
so late that (6) is at most $(1+N)^{-j}$ on the remaining
candidates. Include the finitely many budgets now required
and their uniform row estimates. Also require
$j\le\log(2+N)$ and $M\ge64$. Choose strictly increasing
onsets, and take the last admitted $j$ at each candidate.
If several fixed lists have different onsets take their
maximum first. This gives (1) and keeps (6) rapid. The
choice is numerical and precedes every draw and all masks.
It does not require replacing a fixed plateau by an infinite
one in the selected physical experiment.

Cell means (6) gives $\|T_M(w)\|\le101(\|w'\|+\|f g_M\|)$.
The extra summand divided by $\sqrt a$ is at most $P_N$
pointwise. Thus any fixed power of it still has a rapid
$P$-weighted integral by (6). This proves the first line
of (2) and its pointwise decomposition. The second follows
from $808 M\sqrt a\|w\|\le808 aM P_N$.

## 4. The full uncut coefficient and the high bounds

For any two allowed rows $w,v$, orthogonality and the skew
rule of Edges (1) imply
$$
 \begin{aligned}
 \sum_{\substack{c>0\\\mathrm{distinct\ heights}}}
    |A_c(w,v)-A_c(T_M(w),T_M(v))|
 &\le \|(w-T_M(w))K\|\|v\|\\
 &\quad+\|T_M(w)\|\|(v-T_M(v))K\|\le\varepsilon_N .                \tag{7}
 \end{aligned}
$$
Indeed insert the matching projector on the transposed end,
use Cauchy–Schwarz, and transpose the second difference.
The same bound holds when changing only one endpoint.
For a raw ordinary contact the total variation of *both*
forms together is at most $a P_N$, including zero. This is
an estimate on the ordinary microscopic row. The contact
prescription itself remains fixed as detailed below.

At fixed degree, inserting $T_M$ in uncut centered slots changes
the full integrated absolute coefficient by a rapid amount.
By Cell means (6) the compulsory part stays exactly the same.
The change of the positive exponential of Edges §1 amounts to
multiplication of the **original** polynomial by an exponential
of the skew differences in (7). Each nonconstant term involves
one such small factor and the whole original coefficient on
the complementary sublist. At fixed $s$ the remaining retained
coordinate count is finite. For the measured rows the absolute
integrated bound on the complementary sublist is the one in
[Cuts §2](overlap_window_contacts_dec28.md), using the
alternating action before estimating individual entries.
The same argument applies with fixed equation and birth
coefficients, which are retained unchanged. It is legitimate
to use (7) here because its error is rapid pointwise.

For the high test of Cuts (1) at $b>0$ the sum of absolute
values of a marked centered pair of $T_M$ rows costs at most
$$
    \frac H b\,
           \frac{\|T_M(w)\|}{\sqrt a}
           \frac{\|T_M(v)\|}{\sqrt a} .                            \tag{8}
$$
Here $H$ is the mask bound of Edges (3). In a fixed product
of $m$ such marked pairs use the decomposition after (2).
The all-small product costs $C_{b,H}(1+N)^{-m\delta}$,
and every other term has rapid $P$-weighted integral and
a pointwise polynomial bound. In multiplying by the original
complementary coefficient use the first two steps of Cuts §2.
The error of replacing the remaining coefficient by the reading
on its mixed and birth exponential times the output costs
$a^{1/4000}P_N$ even with the marks. Terms involving the rapid
errors can pay the pointwise polynomial bounds on the mixed
and birth coefficients against $P$. For the all-small term use
their bounded **integrals** against $P$. By (7) the same
estimates hold for the original high entries. Raw marked
contacts cost $aP_N$. This proves Cuts (4) from the cell
comparison under the indicated inputs.

For unmarked equation incidences, independent births and the
specific subtractions we always retain the prescribed rows
and coefficients of Cuts §1. The estimate for the uncut
coefficient substitutes just the ordinary propagating arguments
and, in the raw convention, their ordinary unit contacts.
No argument here changes a fitted action or a physical scalar.
Equation (7) alone cannot be multiplied by the absolute variation
of an arbitrary number of *subdivided* remaining low positions.
That estimate uses the stronger interval bound of Cell means
(6) in [Sharp §2](overlap_cell_sharp_dec29.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
