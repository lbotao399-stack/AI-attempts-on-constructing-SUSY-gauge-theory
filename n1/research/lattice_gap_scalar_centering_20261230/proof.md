# Finite centering, the unit test norm and (19a)

## 1. Input and statement

Use the original [scalar prescription, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/overlap_adjoint_20261205/overlap_division_scalar_dec24.md#L13-L52),
[physical test norm, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/overlap_adjoint_20261205/overlap_division_tests_dec24.md#L15-L88),
[translation note, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/overlap_adjoint_20261205/overlap_antiperiodic_states_dec25.md#L41-L112)
and [vacuum note, §6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L530-L577).
All four links refer to the input in the [README](README.md).
A current has no degree-one scalar. We work with an even insertion, so its
arguments have periodic profile on the torus even in the antiperiodic (AP)
spin convention. Conjugation and changes of bilinear direction are allowed,
using real-linear maps on normed real vector spaces. One may simply take
both spaces to be $\mathbb C$.

Take integers $L>1$, $p>0$, $0\le s\le N$, $0<h\le1$. Write

$$
 d=ph,\quad a_t=hL^{-t},\quad b=a_N,\quad
 n_t=pL^t,\quad m_t=L^{N-t},\quad G_k=\{0,\ldots,k-1\}^4.
$$

Thus $a_t=m_tb$ and $n_tm_t=n_N$ for $t\le N$. In the notes $h=1/n_0$
with $n_0=32\cdot3^{j_0}$. Here $p=d/h$ counts all level-zero sites on a
side of the torus. The symbol $n_t$ in this proof counts sites on that
side, avoiding a factor $d^4$ in the conclusion.

For each $t<N$ take a real-linear density $c_t(r)$ for $r\in G_{m_t}$.
Write $r_t(y)= y\bmod m_t$ coordinatewise. The one-root functional on
$a_t$-periodic tests is

$$
 \Lambda_t(g)=b^4\sum_{r\in G_{m_t}} c_t(r)g(br).
$$

The **input** is the unit-ball estimate
$\|\Lambda_t(g)\|\le A_t=C_\varepsilon L^{(-1+\varepsilon)t}$ whenever
$g$ is $a_t$-periodic along the four axes,
$\sup\|g\|\le1$ and
$\rho_t\|g(y)-g(x)\|\le\|y-x\|_\infty$ on the cover, with
$\rho_t=L^{-9t/10}$. Assume $C_\varepsilon\ge0$ uniform in the allowed
couplings, cutoffs and periods. A bound on the unit ball of the sum
norm instead costs at most a factor two. The proof below may use the
sum of the two seminorm bounds directly. Equivalence of real-component
and modulus conventions costs at most a fixed factor.

This formulation follows from the following physical allocation premise.
Suppose a representative root $T_t$ gives the total scalar on every
$d$-periodic test $f$ by summing its translates,

$$
 R_t(f):=b^4\sum_{y\in G_{n_N}}c_t(r_t(y))f(by)
       =\sum_{k\in G_{n_t}}T_t(f(\cdot+a_t k)).
$$

For $a_t$-periodic $g$ the right side is $n_t^4 T_t(g)$, and the left
side is $n_t^4\Lambda_t(g)$ by counting. Hence $T_t(g)=\Lambda_t(g)$.
The actual one-root bound on original values and their translates applies
by restriction of the lifted unit test. It suffices that the summed
identity hold, even when a label is read on several lifts or in several
entries. No disjointness, positivity or bound on $\sum_r\|c_t(r)\|$
is needed. See [Pullback](ScalarCentering/Pullback.lean).
Deriving that allocation and the one-root size for the full interacting
history remains a physical input.

Assume $f$ is $d$-periodic, $\|f\|_\infty\le H$, and supported modulo $d$
in a cube of side $W\ge0$ in physical coordinates. Use either of the two
derivative conditions in §3. The small-cell application has $W=\ell$ and
$s=s(\ell)$ fixed. All bounds below are uniform in $p,N$ with the displayed
parameters fixed. They hold for each allowed array separately, even if
the arrays change with $N$.

## 2. Literal lattice mean and signs

Define

$$
 F_t(u)=a_t^4\sum_{k\in G_{n_t}}f(u+a_t k),\qquad
 A(f)=b^4\sum_{y\in G_{n_N}}f(by),\qquad
 U_t(f)=\langle c_t\rangle A(f).
$$

Here $\langle c_t\rangle=m_t^{-4}\sum_r c_t(r)$. The map $(k,r)\mapsto
m_t k+r$ is a bijection onto $G_{n_N}$, with $0\le r_i<m_t$. In particular

$$
 \frac1{m_t^4}\sum_r F_t(br)=A(f),\qquad
 a_t^4 R_t(f)=\Lambda_t(F_t),\qquad
 a_t^4 U_t(f)=\Lambda_t(\mathrm{const}_{A(f)}).
$$

The last equality uses $a_t^4/m_t^4=b^4$. For each retained level we
therefore have the exact expression

$$
 R_t(f)-U_t(f)=a_t^{-4}\Lambda_t(F_t-A(f)).                  \tag{1}
$$

In the translation prescription the leading stencil total $P$ is common.
The subtracted expectation contribution $e_{d,N}A(f)$ cancels with the
same contribution to the period mean. The level-$t$ mean over the level-zero
cell equals its own mean since $m_t$ divides $m_0$. Hence the translated
mark is $P-\sum_{t<N}U_t(f)$ and the mark kept from $s$ is
$P-\sum_{s\le t<N}R_t(f)$. Their difference in this order is

$$
 D_s(f)=O_{(s)}(f)-\overline O(f)=
 \sum_{t<s}U_t(f)-\sum_{s\le t<N}a_t^{-4}\Lambda_t(F_t-A(f)). \tag{2}
$$

This sign matters in the [endpoint calculation](endpoint.md).
There is no quadrature residual multiplied by a growing mean coefficient.
See [Residues](ScalarCentering/Residues.lean), [Center](ScalarCentering/Center.lean),
[Scalar](ScalarCentering/Scalar.lean) and [Marks](ScalarCentering/Marks.lean).

## 3. A short-period estimate with support counting

Fix a level, abbreviate $a=a_t$ and $F=F_t$. A step along any coordinate
by $a$ is a cyclic reindexing, with a possible wrap of $d$. This makes
$F$ periodic of period $a$ on every coordinate line. Its pure derivatives
are the same sums of the pure derivatives of $f$.

For any offset and any axis, points meeting an interval $[b_0,b_0+W]$
modulo $d$ have indices in the reduction modulo $n_t$ of the integers in
$[(b_0-u_i)/a,(b_0+W-u_i)/a]$. There are at most $1+W/a$ of these.
Consequently at most $(1+W/a)^4$ grid points contribute, including across
seams. Two translated supports require at most twice this count. In
particular $\|F\|_\infty\le (W+a)^4 H$ and $\|A(f)\|\le (W+a)^4 H$.
The latter follows at every level by the exact average.

On the line let $J$ be $a$-periodic with derivative $v$. If
$\|v(y)-v(x)\|\le D$ for $|y-x|\le a$, apply the mean-value inequality
to $J(y)-(y-x)v(x)$ between $x$ and $x+a$. The endpoint difference has
norm $a\|v(x)\|$, at most $aD$. Thus $\|v\|_\infty\le D$ in any target
norm. Iterating down the chain of derivatives, an oscillation bound $D$
on order $r\ge1$ over distances at most $a$ gives first derivative bound
$a^{r-1}D$. All lower derivatives used as periodic primitives are taken
on the same translated line.

* **Five pure derivatives.** Assume the four pure fifth derivatives are
  bounded by $M$ and each supported in a window of width $W$. Then order
  five of $F$ is bounded by $(W+a)^4 M$. Its order four oscillates by at
  most $a(W+a)^4M$. Each first derivative is bounded by $(W+a)^4 M a^4$.
* **Third derivative modulus.** Assume each pure third derivative of $f$
  is supported in such a window and varies by at most $\omega_t$ over
  distances $\le a_t$ on its own coordinate lines. Order three of $F$
  oscillates by at most $2(W+a)^4\omega_t$, using the union of the two
  supports. Each first derivative is bounded by $2(W+a)^4\omega_t a^2$.
  In particular $\omega_t=M a_t^\gamma$ suffices for the pure
  $C^{3,\gamma}$ condition on distances up to 1.

Here pure derivatives through the indicated order exist along every
coordinate line and have the asserted period. No mixed derivatives are
used. The factor $a^4$ multiplying the translated grid removes the inverse
volume from the support count. See [Window](ScalarCentering/Window.lean),
[Support](ScalarCentering/Support.lean), [Oscillation](ScalarCentering/Oscillation.lean)
and [Profiles](ScalarCentering/Profiles.lean).

Let $B_t$ be four times the applicable first derivative bound. Move from
$x$ to $y$ along the four coordinate directions. Along each one may
also reduce the displacement by a whole number of periods to an interval
of length $a$. We obtain

$$
 \|F(y)-F(x)\|\le B_t\min(\|y-x\|_\infty,a).
$$

Averaging one argument over the actual offsets yields
$\|F-A(f)\|_\infty\le aB_t$. The global Lipschitz bound is $B_t$,
including all lifts required by the test norm. These two conclusions
are essential together.

## 4. Summation

Applying the unit-ball estimate after scaling the centered test by
$B_t(a_t+\rho_t)$, with a separate zero case, gives

$$
 \|R_t-U_t\|\le
 \frac{A_t B_t (a_t+\rho_t)}{a_t^4},\qquad
 \|U_t\|\le \frac{A_t (W+a_t)^4 H}{a_t^4}.                 \tag{3}
$$

The second inequality uses the constant profile $A(f)$.
The head bound $P_s$ is the sum of the second right side over $0\le t<s$.
This is finite for a fixed $s$ independently of $N$ and the period.
As $a_t\le\rho_t\le1$, the smooth case gives
$\|R_t-U_t\|\le 8 C_\varepsilon(W+1)^4 M L^{(\varepsilon-19/10)t}$.
For $\varepsilon<19/10$ this yields

$$
 \|D_s(f)\|\le P_s+8 C_\varepsilon(W+1)^4 M
 \frac{L^{(\varepsilon-19/10)s}}{1-L^{\varepsilon-19/10}}. \tag{4}
$$

In the modulus case the centered term is bounded by
$16 C_\varepsilon(W+1)^4 h^{-2} L^{(1/10+\varepsilon)t}\omega_t$.
Thus summability of this weighted modulus suffices. For
$\omega_t=M a_t^\gamma$ and $q=L^{1/10+\varepsilon-\gamma}<1$ we get

$$
 \|D_s(f)\|\le P_s+
 16 C_\varepsilon(W+1)^4 M h^{\gamma-2}\frac{q^s}{1-q}.    \tag{5}
$$

The original unaveraged subtraction corresponds to $s=0$. Adding its
comparison bound gives a uniform comparison of $O_{(s)}$ with that mark
as well. Equations (4) and (5) are proved for each cutoff in
[SmallCell](ScalarCentering/SmallCell.lean), including empty sums.
For a fixed root exponent one can also allow the critical modulus times
$(1+t)^{-1-\delta}$ with $\delta>0$, directly by the preceding series
test. This last observation is a written consequence.

## 5. Link reflections

Fix an axis and the level-$s$ reflection $x_i\mapsto j a_s-x_i$ for
odd $j$. Its fine index map is $y_i\mapsto j m_s-y_i\bmod n_N$.
For $s\le t<N$ one has $j m_s=(jL^{t-s})m_t$, with odd multiplier
when $L$ is odd. On the local residues the permutation is
$\sigma(r)_i=-r_i\bmod m_t$, with other coordinates unchanged.

Write $P,Q$ for the real-linear reflection actions on profile values and
target values for this axis. Assume
$c_t(r)P=Q c_t(\sigma r)$ for each level. This is the input covariance
at a link plane on its own grid. For a reflected profile $g$, meaning
$g(by)=P f(b\,\mathrm{ref}(y))$, reindexing the actual sum gives
$R_t(g)=Q R_t(f)$ at the retained levels. For **every** $t$ the
permutation of all fine sites gives $A(g)=P A(f)$ and the permutation
$\sigma$ gives $\langle c_t\rangle P=Q\langle c_t\rangle$.
Thus $U_t(g)=Q U_t(f)$ even at the coarser levels where the plane
need not preserve the grid. Equation (2) gives $D_s(g)=Q D_s(f)$.
The position of the coarse planes never enters the head estimate.
See [Mirror](ScalarCentering/Mirror.lean) and [Covariance](ScalarCentering/Covariance.lean).
This proves transport of the scalar correction under the input covariance.
Reflection positivity of a full functional requires its own hypotheses.
