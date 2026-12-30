# Lower bound through a moving resolution and a fixed test

This is conditional on the unmarked inputs in [README](README.md).
The geometry is determined **before** evaluating a target, and
the B calculation can stop earlier than the A calculation.
All side lengths are dimensionless lattice side lengths unless
called physical.

## 1. A nonempty weak region with small total log

Fix $L,h_*$, then take the original delay $x$ sufficiently large.
Recall $\tau_s=S_{x_s}/\sqrt{x_s}$,
$w_s=\tau_s/\sqrt{x_{s+1}}$, $S_y=\exp((\log\log y)^2)$.
Keep $n_0\asymp_L(\log x)^2$ from A. Choose
$$
 s_*=\min\{s\ge0:n_0L^s\ge 4\tau_0^{-1/2}\},\qquad
 J\ge J_*=s_*+1.                                                   \tag{10}
$$
Use the same stop for every $i,J$ and displacement. Here and below
$V_0=(n_0 3^i)^4$. The smallest period gives the lower bound
on all lattice sides at this stop. For first periods
$0\le i<k_0$, $d=3^i$, put $s=s_*$, $n=n_s(i)$, $V=n^4$.
Then
$$
 4\tau_0^{-1/2}\le n\le4L^2\tau_0^{-1/2},\quad
 s_*=O_L(\log x),\quad \tau_s/\tau_0\to1,\quad
                Vw_s=O_L(S_x^{-1})=o(1).                           \tag{11}
$$
Indeed $\tau_0^{-2}=x/S_x^2$ and $x_s=x+O_L(\log x)$.
The delay limits in this proof are only to select the fixed
parameters once. The depth then varies without changing them.

Take the actual $Q$ of [bands §1](bands.md) at side $n$. For
each independent link use the entire ball of radius $n^{-4}$
about it. Its corrected face chords are at most
$\pi/n^2+4n^{-4}<\tau_s/2$ after delay. Every ordinary flag
is absent, the fixed repair is inactive and the exceptional
packing equals one. These are tests on corrected faces. The
representative may have large links on wraps and large
fundamental holonomies. There is no assumption of a single
global weak potential. The obstruction in [flags](flags.md)
explains the scale in (10).

## 2. Testing a tilted occupied range

Use the real-data all-good density, with the tag law integrated,
$$
 \mathcal H_s^B(U)=
 e^{u_s^A-S_s(U)-I_s(U)}
     E_P(e^{R_s(U)})\,\bigwedge(1+C_s)\Psi_P .
                                                                    \tag{12}
$$
Here $S_s(U)$ denotes the actual gauge action at this resolution.
$R_s$ includes **all** regular scalar entries and residuals. The
required value bound is
$\sum_\alpha |r_\alpha(U)|h_*^{l_\alpha}\le C V w_s$
over all labelled monomials, where $l_\alpha$ counts slots.
Use $P$ of bands §3 in the evaluation $E_P$, even in the
presence of the displacement. We need no smallness of
$V\|C_s\|$. In fact the elementary bound on that product is of
order $n^2$.

Use $P',Y,\mathcal F,Z_\pm$ from bands §3. Exactly one
of $Z_\pm$ has complex dimension two and the other is zero.
For the oriented wedge $\Omega_{\mathcal F}$ of that tilted
reference plane, write
$$
 \bigwedge(1+C_s)\Psi_P=j A\,\mathcal U\Omega_{\mathcal F},
 \qquad \mathcal U=\bigwedge(1+Y),\qquad
 A=\det_{\mathcal F}(1+Y^\dagger Y)^{-1/2}.
$$
Here $j=\det_{\operatorname{ran}P}(1+C_s^\dagger C_s)^{1/2}
\ge1$ since $C_s$ maps into the orthogonal complement. Both
orientations are the positive paired ones. The scalar $A$ is
the product of the regular plus projection singular values
on complete complex columns. In particular
$A\ge(c/n)^{6V}$ by the gap. The one mismatching pair is
omitted from this regular product. These determinants implement
one occupied ket for the single Majorana polynomial.

Take a unit $u$ on the unique mismatching line of chirality
$\sigma$ and use $f=u^\dagger$. In the paired coordinates,
$\langle\Omega_+,L_\sigma(f)$ selects precisely
$\Omega_{\mathcal F}$ with sign $+1$, by the two mismatching
signs of A/occupied_words 141–148. Moreover
$\langle\Omega_+,L_\sigma(f)\mathcal U
=\langle\Omega_+,L_\sigma(f)$.
Indeed $Y$ has neither an endpoint on the missing plus line
nor an image on the extra minus line. The occupied test wedge
has only plus vectors and possibly that extra minus pair, all
killed by $Y^\dagger$. This also proves the assertion directly
by taking the exterior adjoint.

Now conjugate every slot by $\mathcal U^{-1}(\cdot)\mathcal U$.
Creations acquire $1-Y$, removals $1+Y^\dagger$, since $Y^2=0$.
Each unit-site column after projection by $P$ or $1-P$ and this
conjugation has norm bounded by a common constant, by (9) and
the absolute sums proved there. Use $h_*$ above this constant.
The norm of a creation or removal is bounded by its vector norm.
The projected particle and hole algebra evaluates exterior
multiplication by products since the two ranges are orthogonal.
It follows by the exponential series that the change in
$\langle\Omega_+,L_\sigma(f)\mathcal U\Omega_{\mathcal F}\rangle$
upon inserting $E_P(e^{R_s})$ just before $\mathcal U$ has modulus
at most
$$
                    \exp(CVw_s)-1\le 1/2.                           \tag{13}
$$
In (13) the only growing factor is $Vw_s$. Taking the norm
$\sqrt{6V}$ of the whole trace here would be too expensive.

By (2) on fixed histories, the full test (1) on the actual
held density dominates this adapted pair test and the latter
is nonnegative. It suffices to use the adapted test pointwise
for the inequality. The integral and the holomorphic family
use only the **fixed** trace (1). At real data the gauge and
stationary scalar bounds from A/division_small (1) at the level
of their absolute factors give
$|S_s(U)|+|I_s(U)|\le C_{L,h_*}(1+x_s)V$. By A/occupied_reset
(1),(7), on the entire disk $|z|<1$,
$$
 |u_s^A-u_0^A|
    \le C_{L,h_*}\sum_{j<s}(1+\log x_{j+1})V_j .
$$
Keep the original bare constant in both, where it cancels.
Taking the modulus of the adapted test in (12), using (13),
and integrating the product balls of Haar mass
$\ge(c n^{-12})^{4V}$ yields
$$
 \begin{aligned}
 D_{i,J}^{B}(z)&:= e^{-u_0^A}T_{s_*}\\
 &\ge\tfrac12(c n^{-12})^{4V}(c/n)^{6V}
                      e^{-C_{L,h_*}(1+x_s)V}
 \ \ge e^{-A_0 V_0}
 \end{aligned}                                                      \tag{14}
$$
for first periods and **every** real $|z|\le1/8$ at $J\ge J_*$.
One may use $A_0=C_{L,h_*}(1+x)L^{4s_*}$ on enlarging the
constant. The complement contributes nonnegatively. Equation
(14) concerns the coarse test, for which the lower comparison
in (5) is essential.

## 3. Propagating the test, without normalizing an analytic vacuum

Use the actual displacement $R_x z$ of A. On the complex disk
$|z|<1$ assume the unmarked absolute bound and holomorphic
dependence through level $s_*$. The full test (1) is linear.
By its norm and the scalar telescoping bound just used,
$$
             |D_{i,J}^B(z)|\le e^{M_0 V_0}\quad(i\ge0),             \tag{15}
$$
where $M_0=C_{L,h_*}(1+x)L^{4s_*}$ suffices. The volume
$V_{s_*}=L^{4s_*}V_0$ here is independent of $J$. No upper
bound of this form on $e^{-u_0^A}z_1$ has been assumed.

For $i\ge k_0$ compare $(i,J)$ and the primed $(i-k_0,J+1)$ at
real displacement $|y|\le1/8$ on the latter. A/division_periods
14–133 and A/overlap_antiperiodic_hierarchy_dec25 113–149 supply
a real $|t|\le1/4$ on the former with the same bare coefficient,
identical couplings and waves on the shared steps, and
$|u_0^A-(u_0^A)'|\le\eta_0 V_0$. These matching tests are made
only on A. With the sign and auxiliary choices in [charts](charts.md),
the original B and the exact substitutions through unprimed
level $s_*$ and primed level $s_*+1$ agree as functions of the
dimensionless variables. In particular
$T_{s_*}(t)=T'_{s_*+1}(y)$. The threshold-dependent expansions
need not agree term by term. The **extra** primed substitution
is contractive on this positive test by (5), since
$e^{\zeta'_{s_*}}\le L$. Thus
$$
                 D_{i,J}^{B}(t)\ge
               e^{-\eta_0 V_0}D_{i-k_0,J+1}^{B}(y).                \tag{16}
$$
This is a comparison at the same external periods of the
dimensionless microscopic law. No physical source of fixed
length has been rescaled in it.

Let $\theta=1-\log4/\log7>L^{-4}$ and take $A_1\ge A_0$ with
$\theta(M_0+A_1)>M_0+\eta_0+A_1/L^4$. The maximum on the real
$[-1/8,1/8]$ satisfies
$$
          \max D^B_{i,J}\ \ge e^{-A_1V_0}\qquad
                    (i\ge0,\ J\ge J_*).                            \tag{17}
$$
Indeed (14) starts induction on $i$. If the bound fails, apply
three lines to $D((e^\zeta+e^{-\zeta})/16)$ for
$0\le\Re\zeta\le\log7$. The image stays in the unit disk.
The left bound is the supposed maximum, the right bound (15).
Every real $|t|\le1/4$ occurs by $\Re\zeta\le\log4$, so
$D(t)\le e^{(M_0-\theta(M_0+A_1))V_0}$. This contradicts
(16) with a maximizing $y$, since $V'_0=V_0/L^4$ and primed
depth is larger.

For completeness put $m_d=\lceil(M_0+A_1)V_0/\log(3/2)\rceil$.
In a disk of radius $3/4$ about a real maximizer remove
Blaschke factors for the zeros up to distance $1/2$ from
its center. Each factor at the center costs at most $2/3$,
so there are at most $m_d$ by (15)–(17) and the maximum
principle. The log deficit from $M_0 V_0$ of the remaining
function's modulus is nonnegative harmonic on the radius
$1/2$ disk. Its value on radius $1/4$ or less is at most
$3(M_0+A_1)V_0$ by Harnack. Each removed factor there is at
least half the distance to its zero. Exclude intervals of
radius $J^{-1-\epsilon}$ about the real parts of those zeros,
for any fixed $\epsilon>0$. At each fixed $d$ the excluded
lengths sum over $J$. Borel–Cantelli, followed by the countable
intersection over $i$ and all 28 labels, gives for almost every
**one common** $0<t<1/8$ eventually at each side
$$
 \boxed{\displaystyle
 e^{-u_0^A} z_1
 \ \ge L^{J-s_*} e^{-\sum_{j=s_*}^{J-1}\zeta_j}
        e^{-3(M_0+A_1)V_0}(2J^{1+\epsilon})^{-m_d}.}               \tag{18}
$$
Here (5) is applied only **after** returning to the real axis.
The wave bound $|\zeta_j|\le C_{L,h_*} w_j$ gives
$\sum|\zeta_j|=o(J)$ by Cesàro. In fact a decaying bound
$O_L(x_{j+1}^{-1/2})$ suffices. Thus the right side at fixed
$d$ is $L^{J-o(J)}$ in the lower-bound sense. For the first
periods one has the stronger estimate from (14) and (5)
without selecting generic targets.

The displacement is a proof parameter throughout. One can
intersect this full-measure set with the previously required
full-measure A restrictions. An arbitrary previously chosen
target may be exceptional. Constants in (14)–(18) can be
very large and the eventual depth depends on side and target.
These estimates concern a compensated **bare** mass coefficient.
They do not specify a physical mass normalization or identify
relative sector weights.
