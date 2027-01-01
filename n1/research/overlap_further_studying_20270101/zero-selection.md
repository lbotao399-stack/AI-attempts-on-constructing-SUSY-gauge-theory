# Summable energy responses on the massless physical trajectory

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We use
[Magnetic denominators](magnetic-denominators.md),
[Mixed normalization](mixed-normalization.md) and
[Energy sign](energy-sign.md). The seam comparison follows
[Vacuum §§5–7](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md).
We give rates on the **whole** geometric period sequence
for the cutoff-limit response. The field selection will
still use good periods. A pressure estimate alone would
allow a nonzero local order parameter.

Put $R_x=x/(8(1+\log x)^{30})$, $I=[0,R_x/8]$,
$d=3^i$, $V=(n_0 d)^4$ and $L=3^k$. Let the displacement
be $\delta=R_x t$. For some fixed $1\le C_1<R_x/100$,
write $I'=[C_1,R_x/8]$. On a common sequence of depths
and each of its fixed nonnegative integer shifts we obtain
\[
  0< r_i=\frac{D_i^P}{D_i^A}\le1,\qquad
  u_i=-d^{-4}\log r_i,\qquad
  \sup_{I'}u_i+\int_{I'}|e_i|\,d\delta\le C d^{-\alpha}              \tag{1}
\]
for some $\alpha>0$, uniformly over the shifts. The ratio
is continued at common zeros. In particular at almost every
single displacement in $I'$, the response $e_i$ tends to
zero through **all** $i$ in the unshifted cutoff limits.
At this displacement the infinite-volume current pair of
[Volume currents §5](volume-currents.md) has
\[
            \omega_\infty\left(
                \bar J_{\rho\dot\alpha}(\partial_\rho f)
                                    J_{\mu\alpha}(g)\right)=0        \tag{2}
\]
for $f=1$ near the support of $g$. Both currents can
be divided by the square root of a single positive
translation coefficient.

## 1. Scalar limits and real zeros

We may increase the lower threshold for $x$ by the fixed
requirements of §2 before selection. In Magnetic denominators
§5 take a common compact limit also for the derivatives of
$\beta_N$ on the displacement interval. This is possible by
the complex Lipschitz bound of [Same vacuum §1](same-vacuum.md).
It agrees with the derivative in
[Trace contrast (3)](trace-contrast.md) by its tail bound.
We denote the shifted limits by a superscript $[j]$ for
depths $N_h+j$ and suppress it when there is no confusion.
Thus all scalar limits below are fixed before choosing
displacements or a second field prescription.

For either $B=A,P$ put
$H_B=M-V^{-1}\log D_i^B$. There is a $\theta>0$
such that
\[
               \int_I\exp(\theta H_B)\,d\delta\le C                 \tag{3}
\]
uniformly. Indeed each function satisfies Magnetic
denominators (1) also in the limit. Use the factorization
of [Vacuum window §3](vacuum-window.md) with real center
$y$ in the eighth interval and radius $3/4$, and the
$m\le C_0 V$ zeros within radius $1/2$ of the center.
The negative logarithm of the remaining factor, divided
by $V$, is bounded on the interval. Each reciprocal root
factor there is at most $2/|t-\Re z_j|$ for a root $z_j$.
If $m>0$ the arithmetic-geometric mean bounds the product
of these upper bounds to power $\theta/V$ by the mean of
their powers $m\theta/V\le1/2$ for small enough $\theta$.
Each such power has bounded integral. If $m=0$ only the
bounded factor occurs. This proves (3) after the fixed
change of variable.

Off the finitely many real zeros put
\[
    \kappa_i=\pi^2\lim\beta_N'/3,\qquad
    e_i=-(4\kappa_i d^4)^{-1}r_i'/r_i .
\]
We have $0<c\le\kappa_i\le C$. These functions are
measurable and the second one equals the physical
$-m_i/a_i$ by Mixed normalization (1). For this pointwise
use we may extract field limits separately at any one
real displacement. The analytic limits retain their values
and derivatives through every such extraction. In particular
there is no uncountable diagonal extraction of fields.
Write $H=H_A$. From Energy sign (1) and (3) one obtains
\[
  \int_I |e_i|^p\,d\delta\le C_p \quad(1\le p<\infty),\qquad
  \int_I(e_i)^-\,d\delta\le C d^{-\alpha}.                          \tag{4}
\]
For the second assertion interpolate the two pointwise
bounds with exponents $\alpha,1-\alpha$, respectively.
Choose $0<\alpha<1$ with $\alpha C<\theta/2$ on the
first exponential and $\eta<\theta/2$ on the second.

The continued ratio is analytic on a neighborhood of the
real interval, is between zero and one there on the real
interval, and is not identically zero by Magnetic
denominators (1)–(2). A zero of any positive order would
give a nonintegrable logarithmic derivative even at an
endpoint. This contradicts (4). Hence $u_i$ is real
analytic through every common zero, with $u_i'=4\kappa_i e_i$
almost everywhere. We also have
\[
       0\le u_i=n_0^4(H_P-H_A)\le n_0^4 H_P
                         \quad\text{almost everywhere}.
\]
Together with (3)–(4) this gives a uniform bound on
$\sup_I u_i$ by the mean plus the total variation.

## 2. Matching bare lattices

Let $K$ be a fixed positive integer and $b=kK$. Compare
$(i,N)$ with $(i-b,N+K)$ for $i\ge b$. The two microscopic
lattices have the same side $n_0 3^i L^N$. In the second
history denote the level-$K$ coupling at displacement $y$
by $x+g_N(y)$. The stationary bound and contraction in
Same vacuum §1 give
\[
 g_N(y)-y=\frac{3K}{\pi^2}\log L+O_L(1)
                                  +O(K C_L/S_0),\qquad
             \frac{398}{399}\le g_N'(y)\le\frac{400}{399}.           \tag{5}
\]
The first error is bounded independently of $K$ by
the stationary endpoint bound. Choose $K$ large, then
$x$ large, to have $1\le g_N(y)-y\le C_1<R_x/100$
on $I$ with fixed $C_1$. Thus $f_N=g_N^{-1}$ on $I'$
lands in $I$ and $1\le\delta-f_N(\delta)\le C_1$.

Here the exact restriction of the fit is important.
Take the solution of the second history at $y=f_N(\delta)$.
Restrict to the suffix from $K$ onward. The stationary
increments on this suffix are those of the first history
because both the physical site counts and the sampling
momenta at each common output agree. The restricted
couplings lie in the first trial disks. In detail, at
its level $s$ the bound about the first center is
\[
       |y|+\left|c_{K}^{\rm second}-x\right|
                          +(r_{s+K}^{\rm fit}-r_0^{\rm fit})/4
                    \le r_s^{\rm fit}.
\]
Indeed $|y|\le r_0^{\rm fit}/64$, the center shift is
bounded for fixed $K$, and $r_{s+K}^{\rm fit}\le2r_s^{\rm fit}$
uniformly after increasing $x$. The two wave radii differ by
at most a factor two by the same fixed shift, and both
solutions lie inside both uniqueness disks. From the bare
end use the identical physical density on the common
sampling lattice, the normalized two-slot reading and
the Hessian near identity exactly as in Same vacuum §§1–2.
Induction gives equality of the waves and the coupling
updates at every shared step. Uniqueness at the terminal
coupling $x+\delta$ identifies the suffix with the first
solution. Thus their **bare** couplings including collar
subtraction agree. This argument compares A fits only.

The seam laws A and P both use this one bare coupling.
Their bare partition functions separately coincide between
the two descriptions. In each ratio the scalar compensation
cancels. For all $i,j$ select also convergence of $g_N$
on $I$ by (5), preserving the index shift. The maps $f_N$
converge uniformly on $I'$ to a bi-Lipschitz $f$ into $I$.
At points where both limiting A denominators are nonzero,
compact convergence gives
\[
              r_i^{[j]}(\delta)=
                         r_{i-b}^{[j+K]}(f(\delta)),\qquad
                                    \delta\in I'.                   \tag{6}
\]
Only finitely many points are excluded for a given pair
of indices, since $f$ is injective. Continuity gives (6)
everywhere on $I'$. This avoids any cutoff division at
a zero of a limiting denominator.

## 3. Decay of both signs and a single selection

Let $U_i=\sup_j\sup_{I'}u_i^{[j]}$. Divide the negative
log of (6) by $d^4$. Since $f(\delta)\le\delta$, the
fundamental theorem of calculus and (4) give
\[
          U_i\le 3^{-4b}
                 \left(U_{i-b}+C\,3^{-\alpha(i-b)}\right).
\]
The integral in this inequality must use the **larger**
interval $I$, since $f$ can leave $I'$. Multiplication
by $3^{\alpha i}$ gives a geometric recursion with
multiplier $3^{-(4-\alpha)b}<1$ and bounded initial
data by §1. Hence $U_i\le C 3^{-\alpha i}$. The signed
integral of $4\kappa_i e_i$ on $I'$ is bounded in
modulus by $U_i$ since $u_i$ is nonnegative. Adding
twice the negative part and using the two bounds on
$\kappa_i$ gives (1).

For any $0<\alpha'<\alpha$ and each fixed shift, (1)
and summation give
\[
          \sum_i 3^{\alpha' i}|e_i(\delta)|<\infty
                                  \quad\text{for almost every }\delta\in I'.
                                                                         \tag{7}
\]
We may take the intersection over all shifts and a countable
sequence of exponents tending up to $\alpha$. Moreover
(3) and the summability of $(2+i)^{-2}$ give eventually
$H_A,H_P\le 2\theta^{-1}\log(2+i)$ at almost every
displacement for each shift. In particular $|m_i|=a_i |e_i|$
also tends to zero with every exponent strictly below
$\alpha$ at those points, uniformly over field extractions
at a given period and shift, by Energy sign (1).

For the physical fields take the unshifted sequence.
Intersect the preceding full-measure conditions with
Magnetic denominators §5 for the entire period list,
and remove all exceptional values in Same vacuum §2.
Fix one such $\delta$ once. In particular we have an
unbounded list of periods on which both deficits are
bounded, the two complex disks there persist, and every
$a_i$ is bounded above and away from zero. Use the
same increasing prescription as in Same vacuum §§3–4
on a recurrent depth subsequence. Select fields and
directions at each of these periods by Fixed period,
then in increasing volume by Volume currents §5,
including limits of $a_i$. All scalar convergences used
above persist. The uniform lower bound on the measured
two-mass derivative at one sufficiently fine fixed
resolution follows from Energy sign (4) with bounded
deficit, so the normalization can still be read from
a nonzero matrix element. For fixed nested fluxes
Mixed normalization (4)–(5) then passes to the
limit on those two masses, with $a=\lim a_i>0$.
For (2) take any fixed pair of tests as in its
statement. At all sufficiently large periods their
shell and support fit in a common lift. The finite-period
answer is $m_i t^\mu_{\alpha\dot\alpha}\int g$.
Its limit is zero by (7).

Finally, for the spatial autocorrelation of Energy sign
§4 and any fixed $R\ge1$, $t\ge1$, we obtain
\[
       0\le A_R^\infty(t)\le C/R .                                 \tag{8}
\]
Indeed (5) there gives compact smooth convergence away
from the diagonal, by one more derivative and distributional
convergence. Pass to the limit in (12) there on the
bounded-deficit list. The factor for the normalized pair
is $1/a$. This statement uses spatial $L^2$ normalization
of the smearing. It does not show convergence of a charge
smeared with a spatial cutoff of height one. Establishing
the full Ward identities and a common physical domain
still requires more than (2) and (8).
