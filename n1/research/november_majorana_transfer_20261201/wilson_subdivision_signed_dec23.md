# Signed Wilson estimates to a mass margin of order $g^{13/6}$

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and C18
at B08, D01, D02 and E07. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
[Target and input](wilson_subdivision_target_dec23.md).
Use [the box estimates (1)–(5)](wilson_subdivision_form_dec23.md)
at **ded9f5a3fd775c02fae8d00137176c5e21522fe3**.

## 1. Signed integral and physical rows

Use the actual Wilson gauge weight $d\mu_{\rm g}=e^{-S_W/g^2}dU$
on periodic links with product probability Haar on the $N^4$ torus,
$\beta=4/g^2$ and $\beta/\log N$ in a fixed compact positive interval.
Use one adjoint Majorana with negative action exponent, charge $C$
and all twelve coordinates per site. At any of the sixteen real spin
signs $\eta$, including physical antiperiodic time with periodic space,
let
$$
 p_\eta=\operatorname{Pf}(-C D_W^\eta(m))/\operatorname{Pf}(C),
 \qquad Z_\eta=\int p_\eta\,d\mu_{\rm g}.
$$
Use the box constant $C_*$ of (4) there and put
$$
 \begin{aligned}
 \epsilon&=g^{1/6},\qquad \rho=\epsilon^{-2},\qquad
 h_0=(\alpha_*-C_*\epsilon)g^2,\qquad \alpha_*=2G_0+4I_W,\\
 d&=\epsilon g^2,\qquad b=m+h_0-d,\qquad d_\tau=d+(1-\tau)b,\\
 &\boxed{-\alpha_* g^2+(C_*+1)g^{13/6}\le m\le0.}
 \end{aligned}                                                       \tag{1}
$$
Here $b\ge0$. For some fixed $c>0$ take
$\delta_N=N^4\exp(-c\epsilon^{-176/9})$ and
$A_N=(1+\delta_N)/(1-\delta_N)$. For all sufficiently large $N$,
uniformly on (1),
$$
        \boxed{Z_\eta>0,\qquad
       1\le \frac1{Z_\eta}\int |p_\eta|\,d\mu_{\rm g}\le A_N .}       \tag{2}
$$

Use the exact estimates and notation of
[transport (2), (3), (8)](../transport_bounds_20261216/wilson/README.md)
at **8314fd03ce72e8798f90ec03964a687ad25e4123** and
[point (9)](../transport_bounds_20261216/wilson/point.md)
at **55964469de207915df011b6bd93d714bf72042dd**.
In particular $P_m$ is the undivided Berezin polynomial of an arbitrary
finite matrix $F$ of original rows. Its squared norm $\|P_m\|_t^2$
sums squared absolute coefficients with weight $t^{|I|}$ on row
subset $I$, $t\ge0$. Use $s_i(F)$ for the matrix singular values.
For the ordered coefficient $J_{2h}$ of $2h$ nonzero rows $r_i$, use
the least sum $D$ of Euclidean torus distances between paired supports
over all matchings, and $0\le\tau\le1$. Then
$$
 \boxed{\begin{aligned}
 \frac1{Z_\eta}\int\sup_{F,t}
   \frac{\|P_m\|_t}{\prod_{i\ {\rm singular\ values}}
                 (1+4t^2s_i(F)^4/(b+d)^2)^{1/4}}\,d\mu_{\rm g}
      &\le A_N,\\
 \frac1{Z_\eta}\int\sup_{h,r_i,\tau}
 \frac{e^{\tau(b+d/2) D}|J_{2h}|}
 {C_2^h\prod_{i\ {\rm rows}}\min\left(
          d_\tau^{-1/2}\|r_i\|_2,
             \sum_{x\ {\rm sites}}\|r_i(x)\|_2\right)}\,d\mu_{\rm g}
      &\le A_N .
 \end{aligned}}                                                      \tag{3}
$$
The rows can depend on all links. Coincidences, null sectors and
arbitrary gauge multipliers of modulus at most one are retained.
The constant $C_2$ is independent of the number of rows. We verify
all changed estimates below.

## 2. One covering set for all sources

For a set $S$ of boxes let $P_S$ be its site projection, $n_S$ its
site count and $\Omega_S$ the event that exactly those boxes fail
the subdivision test (1). Write $G=\Omega_\varnothing$. On every
assignment with all failures covered by $S$ put $D_S=D_0+h_0 P_S$
with $D_0=D_W^\eta(0)$ and $K=\operatorname{Re}D_0$. Use (4)
of the box proof before any deletion and retain the whole mass on
the covered boxes. Positivity on all unused edges gives
$$
 K+h_0P_S+2\rho D_S^\dagger D_S\ge(h_0-2\rho h_0^2)1.
$$
The same holds with unit phases on the seams since the tests live
on contractible subboxes. Use [moving exclusion §2](wilson_moving_exclusion_dec15.md)
at **1404a44f59046f1b6c84db17166b9c9de54104bd**. For a perturbation
$E$ of norm at most $b+d/4$, $\|m+E\|\le h_0-3d/4$ and
$\rho g^4/d=\epsilon^9$. Thus for $f=(D_S+m+E)u$,
$$
 \begin{aligned}
  (d/2)\|u\|^2&\le|\langle u,f\rangle|+4\rho\|f\|^2,\\
  \|(D_S+m+E)^{-1}\|&\le 4/d,\qquad
  \|P'(D_S+m+E)^{-1}P'\|_{\rm tr}\le C\epsilon^{-2} n' .
 \end{aligned}                                                       \tag{4}
$$
The last step uses moving exclusion (3) for the projection $P'$
on any $n'$ sites and its return bound with $N^4g^4\to\infty$.
The trace norm is the sum of singular values.

Let $p_{\eta,S}$ use $D_S+m$ in the original Pfaffian. For real
seams its sign is positive by (4) on continuation to zero mass
and the strictly positive real part above zero. The orientation
at large positive mass uses the even exponent $6N^4$.
When the boxes outside $S$ pass, these statements hold for
**every** setting of the internal links of $S$. Indeed each
pass test only uses links internal to that particular box.
On two endpoints the trace in (4) bounds the derivative of
$\log p_{\eta,S}$ by $C\epsilon^{-2}$ per unit chord speed, by
differentiating the Pfaffian as in moving exclusion §3.
The geodesic comparison factor is at most $\pi/2$. Consequently
the required constant $\epsilon^{-17/8}$ applies at small $g$.

Holding all remaining links fixed, the conditional probability of
failure of every box in $S$ under this positive shifted weight is
at most $e^{-c\epsilon^{40/9} n_S}$ by successive conditioning.
The probability of passage of every one is at least
$1-N^4 e^{-c\epsilon^{40/9}R^4}\ge1/2$, since $R=\lfloor1/g\rfloor$,
$\epsilon^{40/9}R^4\ge\epsilon^{-176/9}/16$ and
$\log N\le C\epsilon^{-12}$. Applying the same union bound with
unit multiplier shows that $G$ has positive Haar measure.
Comparing the two conditional integrals and integrating the exterior
gives the first inequality below. The second adds the shift on $G$
using the projected bound in (4) and
$|\det(1+A)|\le\exp\|A\|_{\rm tr}$.
$$
 \int_{\Omega_S} p_{\eta,S}\,d\mu_{\rm g}
 \le 2 e^{-c\epsilon^{40/9} n_S}\int_G p_{\eta,S}\,d\mu_{\rm g}
 \le 2 e^{(-c\epsilon^{40/9}+C g^2\epsilon^{-2})n_S}
                                          \int_G p_\eta\,d\mu_{\rm g}.
$$
On $\Omega_S$ removing the shift in the reverse comparison gives
$|p_\eta|\le e^{C g^2\epsilon^{-2} n_S}p_{\eta,S}$, including
unshifted zeros. For each fixed $A_0>0$,
$$
 \boxed{\sum_{\substack{S\ne\varnothing\\\mathrm{box\ sets}}}
        e^{A_0 g\epsilon^{-1}n_S}
         \int_{\Omega_S}p_{\eta,S}\,d\mu_{\rm g}
                \le \delta_N\int_G p_\eta\,d\mu_{\rm g}.}           \tag{5}
$$
Indeed $g^2\epsilon^{-2}=\epsilon^{10}$ and
$g\epsilon^{-1}=\epsilon^5=o(\epsilon^{40/9})$. After absorption
the subset cost is bounded by
$2[(1+e^{-c'\epsilon^{40/9}R^4})^{N^4}-1]\le\delta_N$ for a
sufficiently small fixed exponent constant in $\delta_N$.
This proves (2) including the sign of the original divisor.

## 3. Matching and specified points

The leading tilt in transport (5) is the Clifford multiplication
of norm at most $\tau b$, with the scalar Lipschitz potential
smoothed over distance $1/g$. The ratios of its remainders
in (6) there to $d$ are bounded by
$C(\rho g^4+g^3)/d=C(\epsilon^9+\epsilon^5)$.
Thus the tilted inverse has norm at most $2/d_\tau$ and, with
$H=K+g^2 1$, the bound in the $H^{1/2}$ factors is $C g^2/d_\tau$.
For the larger tilt $\tau(b+d/2)$ the mass left before these errors
is $d_\tau-\tau d/2\ge d_\tau/2$, giving the same estimates with
a fixed enlargement. At zero tilt use $2/(b+d)$.
For the source norm use transport (7) with the same determinant
$\Delta(z)=\det(D_S+m-zh_0P_S)/\det(D_S+m)$ on $|z|\le2$.
Its two splittings cost at most $C g\epsilon^{-1}n_S$ in log
by that proof, paid by (5). The skew determinant and exterior
power argument of transport §§3–4 therefore gives the first
bound of (3) including $b=0$. Its nonempty polynomial estimate
(8) and the history convolution in §5 use the same bound.
In the fixed-volume example there $d^{-1}=O((\log N)^{13/12})$
still allows $0<\gamma<1/6$.

For the second bound of (3) the two changes to point §§2–4
concern deletions and the number of large singular values.
First designate any subset of the $2h$ rows as points.
In a passing box outside $S$ use the deletions of subdivision
§2 unless the number of specified points exceeds
$\epsilon^2 n_B/L^4$, with $L$ the largest dyadic side there.
On such a dense box delete everything and impose orthogonality
to the internal kinetic eigenspace below $2h_0$.
This gives $K_B(v)\ge h_0\|v_B\|^2+K_B(v)/2$ on that subspace.
The dimension per box is bounded by
$e^{2h_0 R^2}\operatorname{Tr}e^{-R^2 K_B}\le C$
by the reflected scalar heat estimate of point §2, using now
$h_0 R^2\le\alpha_*$. The total complex codimension is therefore
$$
                    r\le C h L^4/(\epsilon^2 R^4)
                              \le C' h\epsilon^{18}.                 \tag{6}
$$
Every covered box is treated as wholly uncovered for the kinetic
estimate, retaining its full shift and requiring no constraint.
For $K_U$ the sum of internal kinetic forms on all uncovered sets
and $P$ the remaining cube interior projection, subdivision (4)
now gives on the constrained subspace
$$
 K(v)+h_0\|P_Sv\|^2+\rho\|PD_0 v\|^2
           \ge h_0\|v\|^2+\tfrac12 K_U(v),\qquad P K_U=0 .
$$
Thus point (13) holds. The losses $\epsilon^2 h_0+g^3+\rho g^4$
are $o(d)$ in its (14). Each specified point lies in an uncovered
$L$-cube, and the two geometric series of the point evaluation use
$L^{-1}\le2\epsilon$ and $N^{-4}\le d$. The change of the fixed
factor two in that geometric estimate only changes the final
constant. With $d=\epsilon^{13}$ the factors
$(1+C/d)^r$ and $(1+C g^2/d^2)^r$ are both at most $C_2^h$
after enlargement, by (6). This verifies the two rank costs of
point (15) and §4 for arbitrary $h$. The remaining determinant
cost there is $C g^2\epsilon^{-2} n_S$ in log, paid by (5).

The balanced determinant splits, the summation over all sites in
a row designated for the point norm, and the one-divisor disk
bound of point §4 then give the second line of (3), using the
larger tilt in its last paragraph. In both bounds one takes the
supremum only after majorizing by the same $p_{\eta,S}$ times its
single restoration cost. This keeps every source coefficient of
the original polynomial even at an unshifted zero. See
[the physical consequences](wilson_subdivision_window_dec23.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
