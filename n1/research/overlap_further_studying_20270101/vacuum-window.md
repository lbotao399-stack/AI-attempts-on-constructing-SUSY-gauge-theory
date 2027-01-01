# One bare coupling and an inverse-volume analytic window for vacuum division

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless four-antiperiodic-axis
prescription of [Common §1](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md).
Keep the actual Wilson factor, fixed collar, half overlap, all
zero-mode saturations and trivial center background. Write
$n=n_0 3^i$ and $V=n^4$ at the **terminal** level. At cutoff
$N$ the microscopic volume in sites is $L^{4N}V$.

We show how to take a small complex variation of the physical
gauge coupling at **one** real choice of the data, with a uniform
bound for the logarithm of the *ratio* of compensated vacua.
The radius is $c/V$, independent of the ultraviolet depth past
the onset for that period. The proof controls the linear variation
of the logarithm separately. Bounding the absolute values of the
simple poles one at a time can lose a logarithm of the volume.
The conclusion includes the Wilson action cumulants in the
actual integrated measure, with a specified scalar subtraction.

## 1. Exact physical input and conclusion

Let $t=(x_*-x)/R_x$ in the original fit, with
$R_x=x/(8(1+\log x)^{30})$, and let
\[
 b(t)=\beta_N(t)-2\kappa_{\rm collar},\qquad
 D_{i,N}(t)=e^{-u_0(t)}{\cal Z}_{i,N}(b(t)).
\]
All indices of the fit and the scalar are implicit in $b,u_0$.
Use the following unmarked estimates, with their own corrected
scalar and the same physical prescription as the sources.
They are the only field-theoretic inputs to the selection below.

* The intrinsic solution is holomorphic on $|t|<1$, real on
  the real interval, with
  $|b(t)-b(t')-R_x(t-t')|\le R_x |t-t'|/399$.
  This is [Trajectory (6)](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md)
  with the four-axis fit and the
  [corrected contraction §3](../actual_C16_analytic_revalidation_20261231/C16-corrected-unmarked-analytic-clauses.md).
* The function $D_{i,N}$ is holomorphic there, nonnegative
  at real displacement and
  \[
       |D_{i,N}|\le e^{M V},\qquad
       \max_{|y|\le1/8,\ y\ {\rm real}}D_{i,N}(y)\ge e^{-A V}.       \tag{1}
  \]
  $M,A$ are fixed finite positive constants independent of
  $i,N$. These are the **preselection** estimates of
  [Vacuum §§1–2, through (7) and the strip argument](../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md).
  We do not assume a lower bound at the chosen parameter.

**Result.** Given these inputs, after one common depth subsequence,
for almost every $t\in(0,1/8)$ there are $c,H>0$ and an unbounded
subsequence of periods with the following properties. At each
retained period beyond its depth onset,
\[
 \begin{split}
 D_{i,N}(t)&\ge e^{-H V},\\
 \sup_{|z|\le c/V}\left|
     \log\frac{D_{i,N}(t+z)}{D_{i,N}(t)}\right|&\le 1 .             \tag{2}
 \end{split}
\]
The branch is zero at the center. This works inside any prescribed
increasing list of period exponents. Even a frequency property
holds. For almost every such $t$ and each $0<\delta<1$, with
constants allowed to depend on $\delta,t$, the periods satisfying
(2) have upper relative density at least $1-\delta$ in that list.
At every other **fixed** period the two bounds hold with its own
constants. One can intersect countably many full-measure targets
and exclude the countable zeros for the
[actual local mass reading](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md).
A subsequent extraction need only preserve (2), not the density
of admissible periods. The depth choice comes first. This does not
select a separate target for each field or for each variation.

## 2. A real bound for a sum of complex poles

For a conjugation-invariant multiset of $m$ points $a$ in
the plane, counted with multiplicity, define on the real line
\[
        T(x)=\sum_a (x-a)^{-1},\qquad
        U(x)=\sum_a |x-a|^{-2}.
\]
At a pole take infinite absolute value. For all $\lambda>0$,
\[
   |\{x:|T(x)|>\lambda\}|\le 4\pi m/\lambda,\qquad
   |\{x:\sqrt{U(x)}>\lambda\}|\le 4m/\lambda .                       \tag{3}
\]
For the second assertion throw out intervals of radius
$1/\lambda$ around the real parts. Outside, the integral
of each summand is at most $2\lambda$. Apply Markov.

For the first, replace each $a$ by
$\widetilde a=\Re a-i|\Im a|$ and set
\[
             F(z)=\sum_a\frac1{z-\widetilde a},\qquad
             J(z)=\frac{F(z)}{1+i F(z)/\lambda}.
\]
At a real nonpole $\Re F=T$. In the upper half-plane $F$ has
nonpositive imaginary part, so the denominator of $J$ has
real part at least one. At every real pole of $F$ the
singularity of $J$ is removable. On a large semicircle
$J(z)=m/z+O(|z|^{-2})$. Integrating about the upper half
disk and taking imaginary parts yields
$\int_{\mathbb R} -\Im J(x)\,dx=\pi m$. If $b=-\Im F(x)$ then
\[
             -\Im J(x)=\frac{b+|F(x)|^2/\lambda}
                              {1+2b/\lambda+|F(x)|^2/\lambda^2}.
\]
This is nonnegative everywhere and at least $\lambda/4$
when $|F(x)|\ge\lambda$, proving (3). This proof includes
real roots of high multiplicity.

## 3. Uniform control before any physical division

Apply the argument to a function $D$ satisfying (1) at a
given $V$, including a compact limit on $|t|\le9/10$.
Choose a real maximizer $y$ there on $[-1/8,1/8]$.
List the zeros $a$ in $|a-y|\le1/2$ and write
\[
   e^{-MV}D(z)=G(z)\prod_a
    \frac{R(z-a)}{R^2-\overline{(a-y)}(z-y)},\qquad R=3/4.
\]
Each factor has unit boundary modulus. Thus $|G|\le1$
in the disk and $G$ has no zero through radius $1/2$.
At the center every factor has modulus at most $2/3$,
so $m\le (A+M)V/\log(3/2)$ and
$-\log|G(y)|\le(A+M)V$. On $|z-y|\le3/8$ Harnack
bounds $-\log|G|$ by $7(A+M)V$. In particular on
$|z-y|\le5/16$ the logarithmic derivative of $G$ is
bounded by $C V$. For instance differentiate the Poisson
formula for the real part of the logarithm on circles
of radius $1/16$ and use Cauchy–Riemann. The denominators
of the displayed factors contribute at most another
$CV$ to this derivative.

For $0<x<1/8$ put
\[
  B_D(x)=1+M-V^{-1}\log D(x)+V^{-1}(|T(x)|+\sqrt{U(x)}).
\]
The same root list is used in $T,U$. The first deficit
is nonnegative and has bounded integral independent of
$V$, since each numerator contributes at most the
integrable function $C+(-\log|x-\Re a|)_+$ and the
denominators are bounded. By (3),
\[
   |\{B_D>K\}|\le C/K\quad(K\ge2),\qquad
               \int_0^{1/8}\sqrt{B_D(x)}\,dx\le C .                  \tag{4}
\]
If $B_D(x)\le K$, then every root is at least $1/(KV)$
from $x$. For $|z|\le c_0/(K V)$, take $c_0<1/32$.
The sum of the numerator log changes differs from $zT(x)$
by at most $2|z|^2 U(x)$, by the scalar power series.
With the other derivative bounds just proved the total
logarithmic change is at most $C c_0+c_0+2c_0^2$. Choose
$c_0$ to make this at most $1/4$. Also $D(x)\ge e^{-K V}$.
The argument controls the complex log with its phase,
including along nonreal directions.

## 4. The same selection for the family

On every fixed torus (1) gives compactness on $|z|\le9/10$
by the interior Cauchy bound. Extract a single increasing
sequence of depths by a diagonal argument over the countable
period list. Every resulting limit $D_i$ obeys (1), so its
real zeros can be discarded as a countable exception.
For a prescribed sequence $i_m$, Fatou applied to (4) gives
\[
 \liminf_{n\to\infty}\frac1n\sum_{m=1}^n
                          \sqrt{B_{D_{i_m}}(t)}<\infty
\]
for almost every real $t$ in the target interval. Fix such a
$t$ and bound those means by $C_t$ along a subsequence of
prefix lengths. For $K>(C_t/\delta)^2+2$, at most fraction
$\delta$ of each of these prefixes fails the bound
$B_{D_{i_m}}(t)\le K$. This proves the density assertion for
the limiting functions. For every one of the resulting good
periods the limit has no zeros on the stated closed disk
and has minimum modulus at least $e^{-KV-1/4}$ there.
By compact convergence we may require
$|D_{i,N}/D_i-1|\le1/8$ throughout this disk for all later
chosen depths at the fixed period. The log difference of
this last ratio between center and any point is at most
$2\log(8/7)$. This proves (2) with $H=K+1$, $c=c_0/K$.
For an individual other period use its finite $B_{D_i}(t)$.
The construction needs no lower bound on the speed of
convergence and persists on the recurring depth subsequence
of [the changing schedule](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md).

## 5. The compensated Wilson response in bare units

Set $b_*=b(t)$ at the same period and depth, and let
$s(w)$ be the inverse of $b$ at $b_*+w$ near $t$.
On $|w|\le c R_x/(2V)$ it is well defined, holomorphic
and takes values in the disk of (2). Indeed the error
from $R_x$ times the identity has Lipschitz constant
$R_x/399$, so the fixed point map
\[
      s\ \mapsto\ t+w/R_x-
                 [b(s)-b(t)-R_x(s-t)]/R_x
\]
is a strict contraction of the closed disk into its
interior. This also gives analyticity on a neighborhood
of the indicated $w$ disk.

Put $\mathcal U(w)=u_0(s(w))$ including the restored
microscopic constant and all the wave and scalar resets
in the **fixed** fit. Define the bare plaquette sum
$P=\tfrac12\sum_p \operatorname{Tr} U_p$, one copy per
unoriented square. In this convention the exact Wilson
factor is $\exp(bP)$, by
[Startup (1)](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
and restoration of the constant. The remaining collar
and the massless Majorana polynomial do not depend
explicitly on $b$. There is no insertion from a
regulator mass. Hence at finite cutoff
\[
  \log\langle e^{wP}\rangle_{b_*}
          -({\cal U}(w)-{\cal U}(0))
       =\log\frac{D_{i,N}(s(w))}{D_{i,N}(t)} .
\]
In particular along the retained sequence and at
every fixed positive integer $a$,
\[
   \left|{\rm cum}_{b_*}(\underbrace{P,\ldots,P}_{a})
                 -{\cal U}^{(a)}(0)\right|
               \le a!\left(\frac{2V}{c R_x}\right)^a .              \tag{5}
\]
This follows by Cauchy from (2). Equivalently the
subtracted intensive cumulant generating functions at
$w=\zeta/V$ form a bounded normal family of logarithms
on $|\zeta|<cR_x/2$. The remainders in (5) admit common
subsequential limits after dividing by $V^a$, first at
each fixed period along the cutoff sequence, then
along the retained period sequence. The physical volume
and $V$ differ by the fixed factor $n_0^4$.

For any undivided insertion polynomial $O$ held fixed
at $b_*$, including a repeated odd Ward operation
with all its coefficient choices then held fixed, set
\[
        F_O(w)=
        \frac{e^{-{\cal U}(w)}}{D_{i,N}(t)}
                         \int O\,d\mu_{b_*+w}
\]
where $\mu$ is the original unnormalized gauge and
Berezin weight. In particular $F_1(0)=1$ and
$e^{-1}\le |F_1(w)|\le e$ on the same disk.
For fixed coefficient labels the derivative of order
$a$ of the normalized reading equals the joint
connected moment with $a$ copies of $P$. With
$\rho=cR_x/(2V)$ its modulus is bounded by
\[
              e\,a!\rho^{-a}\sup_{|w|\le\rho}|F_O(w)| .              \tag{6}
\]
Take this statement coefficientwise for a source
polynomial. If the observable has fitted coefficients
that also vary, the product rule must include the
derivatives of those coefficients. A vacuum log never
fixes them.

This is a bound on the cost of division in a common
disk. The numerator in (6) still requires its own
source estimate. The real lower in (2) suffices for
division at each fixed period even without changing
the coupling. The estimate gives no zero-free disk
of fixed physical radius in a mass variable, no
production rate for a nontrivial index, and no value
of the chiral square.
