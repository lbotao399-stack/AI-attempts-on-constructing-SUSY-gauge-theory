# Independent height cuts beside a retained word

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a46a9039c29758ef916a25de513c31ee056b09d5).

Use [Tight (1)–(10)](overlap_window_tight_dec29.md) with exactly its
hypotheses, including [November §§7–16, 48, 118–120 and 122.2](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Keep the same massless adjoint half-overlap, all four antiperiodic
spin seams, selected period $d$, fixed retained level $l$, entire history,
single original divisor and increasing schedule. Constants below can
depend on $d,l$ and the indicated finite degrees and exponents.

## 1. A sharp estimate in the mass unit

Write $P=P_l(\varnothing)$ for the norm of the whole retained
coefficient, $q_N$ for the physical mass unit, $B=B_{l,N}$ and
$M=M_{l,u}=a_l/a_u$ for the change at level $l\le u\le N$ of
[Carry (9)–(11)](overlap_window_carry_dec29.md). Use any fixed
number $m\ge2$ of rows $w_i$ of $B$ and the whole projector $E_c$
of the microscopic singular height $c$. Set
$\rho_\Lambda(c)=\min(1,c/(\Lambda q_N))$, including zero.
The $m$ marked rows in $\mathcal W_l$ precede the remaining
unmodified rows of $B$ in the original exterior order.

For $0<\eta<1$, $\Lambda\ge1$ and any chosen position $j$,
$$
\begin{aligned}
 &\left[
 \sum_{\substack{c_1,\ldots,c_m\ge0\\\mathrm{distinct\ height\ sets}}}
 \left(\prod_{i\ne j}\rho_\Lambda(c_i)\right)
 \left\|\mathcal W_l(w_1 E_{c_1},\ldots,w_m E_{c_m})\right\|
 \right]\\
 &\hspace{40mm}\le C_{m,\eta}\,
             \Lambda^{-\lceil(m-1)/2\rceil+\eta}.                    \tag{1}
\end{aligned}
$$
Each sum uses its own copy of the set of distinct heights.
The values in different positions may coincide. Position $j$
has **no weight**, including at the kernel. Its cut may depend on
all the other heights and the draw. The same bound holds with the
product replaced by its maximum over $j$, increasing the constant.
In particular two opposite rows satisfy
$$
 \left[\sum_{\substack{c,d'\ge0\\\mathrm{height\ pairs}}}
   \min\left(1,\frac{\max(c,d')}{\Lambda q_N}\right)
   \|\mathcal W_l(w_1E_c,w_2E_{d'})\|\right]
       \le C_\eta\Lambda^{-1+\eta}.                                 \tag{2}
$$
In contrast to the empty component test, the rows can hit
different partners in the retained exterior coefficient.

Replace any subset of the marked rows simultaneously by the
corresponding rows of $T(u)$. In (1) take the norm of the
**difference** of the two coefficients at the same tuple.
The bound improves to
$$
                 C_{m,\eta} M^{-\kappa_m}
                         \Lambda^{-\lceil(m-1)/2\rceil+\eta},
                 \qquad \kappa_m>0 .                               \tag{3}
$$
The bounds include bounded measurable combinations at the fixed
output. They apply before the integration in the sense that all
absolute values and all height sums are taken first. They use
the mixed removal identity of [Mixed §2](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
and [Signed (1)–(3)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md)
in finite dimension. We prove the uniform constants below.

## 2. Two endpoints of one contraction

Let $Z\ge1$ be the variable of Tight §3, with $[PZ]\le C$.
In pointwise estimates below take $P>0$. For sets of rows $Y,V$
let $U_\Lambda(Y,V)$ be the maximum over their rows $f,g$ of
the sum of $\rho_\Lambda(c)|A_c(f,g)|$ over positive heights.
Write $h_\Lambda$ for $h$ of Tight (6) with this weight.
For each arbitrarily small $\epsilon>0$, Tight (8)–(10) and
(7) give
$$
 \begin{aligned}
 h_\Lambda(B)+U_\Lambda(B,B)&\le
          C_\epsilon (Z\Lambda)^\epsilon/\Lambda,\\
 h_\Lambda(F(v))&\le C_\epsilon Z^{1+\epsilon} M_{l,v}^{-1/4},
       \qquad F(v)=B-T(v).
 \end{aligned}                                                       \tag{4}
$$
The first line uses the switch **chosen in Tight**, independently
of the prescribed $u$. By Tight (6) a contraction also costs at
most $h_\Lambda(Y)|V|_*$, with
$|V|_*=\max_{g\in V}\|g\|/\sqrt{q_N}$.
Use either order, and $|T(v)|_*\le C_\epsilon M_{l,v}^\epsilon$.

For $Y,V$ from $B,T(u),F(u)$ the crude bound is therefore
$$
          U_\Lambda(Y,V)
           \le C_\epsilon M^{2\epsilon}Z^\epsilon
                                      \Lambda^{-1+\epsilon}.        \tag{5}
$$
Expand $F(u)=B-T(u)$ for this bound. If one endpoint is
$F(u)$ the second estimate is
$$
          U_\Lambda(F(u),V)
           \le C_\epsilon Z^{1+\epsilon} M^{-1/4+2\epsilon}.         \tag{6}
$$
Indeed the case $V=T(u)$ follows from (4). For $V=B$ take
$B=T(u)+\sum_{v=u}^{N-1}(T(v+1)-T(v))$ in the **second** row,
where the sum runs over changes of level. In the term at $v$ use
(4) on $F(u)$ up to the starting term only. For the increment
write $F(u)=T(v)-T(u)+F(v)$ and use (4) on
$F(v)-F(v+1)$ against $T(v)-T(u)$, and on $F(v)$ against
$T(v+1)-T(v)$. The resulting series is bounded by
$$
 C_\epsilon Z^{1+\epsilon}
       \sum_{\substack{u\le v<N\\\mathrm{levels}}}
          M_{l,v}^{-1/4+2\epsilon},
$$
using $M_{l,v+1}\le C_l M_{l,v}^2$. Consecutive ratios are
at least three. This proves (6) and subtraction handles $V=F(u)$.
These estimates do not require a power of $M_{l,N}$ at a fixed $u$.

## 3. An unrestricted spectral sum in a single position

For a row $w$ write
$$
 J(w)=P^{-1}\sum_{\substack{c\ge0\\\mathrm{heights}}}
           \|\mathcal W_l(w E_c)\|,\qquad
 E^2=\sum_{\substack{i\\\mathrm{microscopic\ coordinates}}}
                      \|\mathcal W_l(i)\|^2,\qquad
 X=\sqrt{q_N}\,E/P .
$$
All three normalized estimates below are only on $P>0$.
Set $J,X$ to zero outside this set. By
[Retained (1)](overlap_division_retained_dec24.md),
$E^2=2P\sum_e P_l(e)$ with $e$ ranging over microscopic lines.
In particular
$$
                         [P X^2]\le C                               \tag{7}
$$
by Tight (2). On $P=0$ the actual singleton kets all vanish.

For $q_N\le1/2$, the positive spectral subspace with $c\le q_N$
satisfies
$$
  \max_{w\in B}\|w\mathbf1_{(0,q_N]}(|D|)\|/\sqrt{q_N}
             \le 2 h_1(B),
$$
since $c\,|K|=\sqrt{1-c^2}$ there. Finitely many initial
depths may be absorbed in the constants by the finite row
norms and Tight (2). On the small positive heights use
orthogonal Cauchy–Schwarz with $E$. For $c>q_N$ expand
$w E_c$ on one output coordinate as in [Edges (2)](overlap_window_edges_dec28.md),
bounding the exterior multiplication by the norm of its
one-form. For $w\in B$, $\|\mathcal W_l(w)\|\le P$ since
the row is an output coordinate. Subtraction of all positive
heights recovers $c=0$. Thus
$$
 \begin{aligned}
  \max_{w\in B}J(w)&\le C_\epsilon Z^\epsilon(1+X),\\
  \max_{w\in T(u)}J(w)&\le C_\epsilon M^\epsilon X .                \tag{8}
 \end{aligned}
$$
The second line is ordinary orthogonal Cauchy–Schwarz,
including the kernel. Consequently all three families
$B,T(u),F(u)$ have $J$ at most
$C_\epsilon M^\epsilon Z^\epsilon(1+X)$. The first line
also gives $[P J(w)^p]\le C_p$ for $w\in B$ and $1\le p<2$.

For $f\in F(u)$ we have the second bound
$$
       J(f)\le C_\epsilon Z^{1+\epsilon} M^{-1/4+2\epsilon}.         \tag{9}
$$
For $0<c\le q_N$ use the signed count of Signed (1).
On each output component move $E_c$ from $f$ to a retained row.
The positive height has the same number of slots of each
chirality, since its only contractions are mixed. The sum of
absolute values on this new position is bounded by
$$
 C_l \max_{w\in B}\|w\mathbf1_{(0,q_N]}(|D|)\|
       \left(\sum_{\substack{i\\\mathrm{microscopic\ coordinates}}}
                 \|\mathcal W_l(f,i)\|^2\right)^{1/2}
 \le C_l h_1(B)D(f)
$$
with $D(f)$ of Tight §3. Here the rest of the component
is literally a sublist of the retained coordinates. For
$c>q_N$ apply (6) with $\Lambda=1$ and multiply by $C_l P$.
The remaining zero atom costs the positive sum plus
$\|\mathcal W_l(f)\|$. Now $D(f)/P\le Z M^{-1/4}$ proves (9).
No cancellation between terms of the absolute height sum
was assumed.

## 4. Counting occupied slots

For fixed heights remove one of the weighted rows by
[Edges §1](overlap_window_edges_dec28.md). Its height is
positive whenever the weight is nonzero. It pairs either with
another marked row at that very height or with an unprojected
output coordinate. In the latter case expand in the original
ordered coefficient and delete that coordinate. The remaining
output is a sublist, of which there are finitely many at $l$.
Continue until no weighted row remains. Each removed pair
costs at most (5), since a second weight is at most one.
There are at least $r=\lceil(m-1)/2\rceil$ such pairs and
at most $m-1$. In a term where position $j$ survives, pay
$P J(w_j)$ by (8). Otherwise pay $P$. In particular on
$P=0$ every term vanishes, also when the unweighted position
supplies a compulsory column.

First use $B$ only. By (4) and (8) the bound before integration
is
$$
   C_{m,\epsilon} P Z^{m\epsilon}(1+X)
                        \Lambda^{-r+m\epsilon}.
$$
Take $m\epsilon\le\min(1/2,\eta)$. By (7), $[PZ]\le C$ and
Cauchy–Schwarz this proves (1).

For (3) telescope the indicated substitutions. Each term
contains an $F(u)$ position. In any contraction pattern
either that position is removed or it is the last singleton.
In the first case interpolate (5) with (6), giving weight
$\lambda$ to (6). In the second interpolate the crude (8)
with (9) in the same proportions. Keep (5) and the crude (8)
elsewhere. The result in both cases is at most
$$
 C_{m,\epsilon,\lambda}
 P Z^{m\epsilon+\lambda}(1+X)
 M^{2m\epsilon-\lambda/4}
 \Lambda^{-r+m\epsilon+\lambda}.
$$
Choose $\lambda=\min(\eta/2,1/4)$ and
$\epsilon=\lambda/(16m)$. Then $m\epsilon+\lambda\le
\min(1/2,\eta)$ and one can take $\kappa_m=\lambda/8$
in (3), with this dependence on $\eta$. The same proof
works for any common draw-dependent switch bounded below
by $u$, with the gain stated at $u$. The estimates are
pointwise until this last integration. Thus one can take
suprema over all bounded joint masks before integration.

## 5. Limit order and the remaining test

Under [Mass unit (8)](overlap_window_mass_unit_dec29.md)
one can put $\Lambda=b a_N/q_N$ in (1)–(3) whenever
$b a_N\ge q_N$. In particular the right side of (1)
goes to zero for every fixed $b>0$ and even for
$b=b_N$ with $b_N x_N\to\infty$, at fixed $l,d$.
For $m=2$ the second slot can lie anywhere inside the
low interval, including the kernel, while the first
is restricted to this high tail. In (3) one may also
use $c\ge q_N M^{-\alpha}$ on each weighted row,
with cost at most $M^{(m-1)\alpha}$ by using
$\Lambda=1$ in that estimate. This still gives
convergence when $(m-1)\alpha<\kappa_m$ and $M\to\infty$.
All of these statements concern the centered word. An
uncut unit contact on other rows can be taken out by the
original contact expansion.

The estimate leaves the rectangle with **two** independently
subdivided small heights. In (2) the multiplier on it
is $\max(c,d')/(\Lambda q_N)$. Dropping this factor would
require a new argument. The height of the microscopic
matrix is distinct from the Hamiltonian of a vacuum sector.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
