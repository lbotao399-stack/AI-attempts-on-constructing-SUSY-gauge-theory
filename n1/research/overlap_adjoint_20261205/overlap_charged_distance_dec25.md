# Spatial moments of every order strictly above two

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [measures (1)–(4)](overlap_charged_measures_dec25.md)
and [powers (3)](overlap_charged_powers_dec25.md)
through **2b5057338a6701ffbc961623c664e8528345bbd6**.
For the two positive charged probes, with $r$ the
physical maximum distance, we prove
$$
 \boxed{\displaystyle
  \sup_N\int r(x,y)^{2+\epsilon}\,
                 d\mu_{N;\sigma,\sigma'}(x,y)<\infty
                         \quad\text{for every }\epsilon>0 .}        \tag{1}
$$
The supremum is over retained cutoffs at fixed
period. We will also exclude any hidden diagonal
mass of these weighted measures. We need better
estimates than the general $C^4$ profile bound.

## 1. Two linear columns without the initial collision change

Use the two raw columns (1) of measures, with
independent numerical reference vectors of
uniformly bounded size as in transport (5).
For their product first use no scalar or
degree-two change at the bare level. Keep the
same unmarked data, expansion and placements.
In particular this computation is of the
unsubtracted positive integral. The relation
to the subtracted integral on diagonal zeros
is measures §2.

Use [tests §§1–3](overlap_division_tests_dec24.md),
blob **91e6fc7d795a6984db065e1c4855a78dffcd575b**,
with the following sharper test cost for this
calculation. At level $s$ give each of the two
even profiles the norm
$$
             \max\{\|f\|_\infty,L^{-s}\operatorname{Lip}(f)\}
$$
on the original positions in the stated support.
We use only restriction to a smaller support
and the first estimate of tests §2. No constant
cancellation on a general input support is
required. Restriction of coarser tests still
costs one, so [connected (2)–(3)](overlap_division_connected_dec24.md),
blob **410a60374454c009fc491f795d845805283f7f17**,
hold with this cost. Indeed both estimates
apply to a fixed test restriction before the
norm is taken, using uniform entrywise bounds
and their products there. The $P_w^{\rm c}=0$
improvement of tests (3) is unused.

For the **single** column $D_s^o$ in tests (4),
the argument sites are all below the one root,
irrespective of the actual link support.
On a child cell the difference from the
value at the parent site is at most
$C a_s L^s=C/n_0$ and its child Lipschitz
cost is at most $1/L$. Thus the same induction
as in tests (5), using $n_0\ge L$, has error
multiplier $C L^{-1+1/100}$ and the bound
$\|D_s^o\|\le K$. The constant part uses
inverse (2). This proves that in the root
norm (1) of connected, at unit radii, each
linear nonscalar increment $J_s$ has bound
$$
                      \|J_s\|\le C_\eta L^{-(1-\eta)s}              \tag{2}
$$
for arbitrary $0<\eta<1/10$, by powers (3).
Each single scalar is zero by charge. In
particular products of single scalars are absent.

Let $H_s$ be the coefficient with both labels
in the nonscalar arrays and $W_s$ the extra
scalar extracted on the step to $s$, keeping
its full support data. Start with $H_N=0$.
The coefficient of the two labels is finite
by nilpotence. Its two contributions are the
linear term on $H_{s+1}$ and the product
on the two $J_{s+1}$'s. Use connected (2)–(3)
and $p_s\le C_\eta L^{\eta s}$ by
[collision (2)](overlap_division_collision_dec24.md).
Then
$$
   \|H_s\|+\|W_s\|\le C L\|H_{s+1}\|
                           + C_\eta L^{-(2-3\eta)s}.
$$
Here $C$ is fixed before $L,h$. Connected
(3) is used on the quadratic coefficient,
so unit radii need no smallness assumption.
Equivalently use small radii first and
cancel their product. Since
$C L^{-1+3\eta}<1/2$ for all such $\eta$
by the initial choice of $L$,
$$
              \|H_s\|+\|W_s\|\le C'_\eta L^{-(2-3\eta)s}.           \tag{3}
$$
The support exponent in this estimate is
two and the scalar norm is per assigned root.

## 2. A trigonometric test

For an axis $\mu$ and integer $m\ge1$ use the
nonnegative function
$$
     f_m(x,y)=|e^{2\pi\mathrm i m x^\mu/d}
                           -e^{2\pi\mathrm i m y^\mu/d}|^4 .
$$
Write it as the sum of five products
$e^{2\pi\mathrm i j m x^\mu/d}e^{-2\pi\mathrm i j m y^\mu/d}$
with coefficients $1,-4,6,-4,1$ for $j=-2,-1,0,1,2$.
At level $s$ let $u=m L^{-s}$. A scalar
entry in (3) of cover $n$ evaluated on this
combination costs its test norm times at most
$$
             C_{d,\eta} L^{\eta s}(1+n)^4
                       \min\{u^4,(1+u)^2\}.                         \tag{4}
$$
In fact the trivial estimate is $C_d(1+u)^2$.
For $u\le1$ take a lift when possible, about
a common point in the support. On that lift
the distance of every argument from the center
is at most $D=C(1+n)b_s a_s$ by tests §1,
with $b_s=b(x_s)$. Expand the first exponential
through order three about the center and,
for each term of order $k$, the second through
$3-k$. All terms with total order through
three cancel since the value and the first
three derivatives of the fourth difference
vanish at zero. For an order $k>0$ Taylor
term, or the remainder after order $k-1$,
the norm cost on these sites is at most
$$
                  C_d m^k(D^k+L^{-s}D^{k-1}).
$$
For the remainder this uses the value and
the first derivative bounds of the integral
Taylor formula. For a degree-zero constant
use one. Each surviving term therefore costs
at most $C_d (1+n)^4(1+b_s)^4 u^4$,
including the untouched exponential at the
first order-four remainder. For a long
support with $D\ge d/8$ the same expression
pays a fixed constant since $m\ge1$. Finally
$(1+b_s)^4\le C_\eta L^{\eta s}$. This proves
(4) and uses the **signed** sum of the five
tests inside each entry.

There are $(n_0 d)^4 L^{4s}$ possible root
sites. Pay $(1+n)^4$ by the spare cover,
and sum the scalar contributions using (3).
The terminal nonscalar integral with these
two arguments costs at most $C_d(1+m)^2$
by (2)–(3) at $s=0$ and
[scalar §4](overlap_division_scalar_dec24.md):
extract degree two from the finite terminal
exponential and packing, with either one
degree-two coefficient or two degree-one
coefficients. The same unmarked vacuum lower
bound applies. The scalar of degree two
multiplies only the unmarked vacuum. Consequently
$$
 \begin{aligned}
   0\le\int f_m\,d\mu_{N;\sigma,\sigma'}
     &\le C_{d,\eta}\left((1+m)^2+
       \sum_{\substack{0\le s<N\\\mathrm{steps}}}
          L^{(2+4\eta)s}\min\{u^4,(1+u)^2\}\right)\\
     &\le C'_{d,\eta}\,m^{2+4\eta}.                                \tag{5}
 \end{aligned}
$$
For $L^s\le m$ sum $4m^2 L^{4\eta s}$.
For $L^s>m$ sum $m^4 L^{-(2-4\eta)s}$.
This summation keeps $N$ unrestricted.
## 3. Every smaller physical shell

For $j\ge0$ on the shell
$d\,2^{-j-2}\le r(x,y)\le d\,2^{-j-1}$ use $m=2^j$.
An axis attaining the maximum has
$1/4\le m r(x,y)/d\le1/2$. On that axis
$f_m\ge4$. Thus (5) bounds the entire mass
of this shell by $C_{d,\eta}2^{(2+4\eta)j}$.
For $0<\delta\le d/2$, take $0<4\eta<\epsilon$
with $\eta<1/10$. Summing the geometric tail gives
$$
 \boxed{\displaystyle
       \int_{r\le\delta}r^{2+\epsilon}\,
                           d\mu_{N;\sigma,\sigma'}
                   \le C_{d,\epsilon,\eta}\delta^{\epsilon-4\eta}.} \tag{6}
$$
The contribution at $r=0$ is zero at each
finite cutoff. This proves (1). In particular
the fourth-order weighted measures in measures
§3 for two insertions have **no** diagonal
mass in the limit. By that result off the
diagonal and (6) the measures weighted by
$r^{2+\epsilon}$ converge weakly for all
$\epsilon>0$ on the same subsequence. This
holds also on the separately extracted rank
strata and measurable restrictions there.
The first power in (6) can be used against
absolute values of arbitrary bounded spectators.
Convergence for a varying spectator still
requires an extraction or a separate comparison.

For example, write $1<\alpha\le2$ and use
(2) of measures. Then
$$
  \left(\frac{a^4\|C_{N,0}\|}{h^2}\right)^2
  \mathbb E_0
  \sum_{\substack{o,o'\\\mathrm{site\ pairs}}}
       r(ao,ao')^{2\alpha}\|K(o,o')\|_{\rm HS}^2
       \le C_{d,\alpha} .                                          \tag{7}
$$
The tail on $r\le\delta$ is bounded by
$C_{d,\alpha,\eta}\delta^{2\alpha-2-4\eta}$
for $4\eta<2\alpha-2$. The orientation factor
is exactly the one in measures (1). These
bounds do not include the endpoint $\alpha=1$
or a spectral projection inside $K$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
