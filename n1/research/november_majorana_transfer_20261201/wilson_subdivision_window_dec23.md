# The two physical determinants and local mass variations

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14 and C18
at B08, D01, D02 and E07. Li Botao, human operator. OpenAI Codex GPT-6
/root, 23 December 2026 UTC. [Target and input](wilson_subdivision_target_dec23.md).
Use [the signed estimates (1)–(5)](wilson_subdivision_signed_dec23.md)
at **04b89ffcff9b7399a0067cdd8845ef04055856a7**, keeping their entire
law, original negative exponent, charge divisor and source ordering.

## 1. Spin changes and physical resolution

Keep $\beta=4/g^2$ with $\beta/\log N$ in a fixed compact
positive interval. The bounds in this section hold uniformly
for every sufficiently large integer $N$. On the closed
interval (1) of the signed estimates, for signs
$\eta,\xi$ differing on one axis,
$$
  \boxed{\frac1{Z_\xi}\int |p_\eta-p_\xi|\,d\mu_{\rm g}
                  \le C N^3(1+b+d/4)^{-N}.}                         \tag{1}
$$
Apply the [Laurent argument in moving exclusion §4](wilson_moving_exclusion_dec15.md)
at **1404a44f59046f1b6c84db17166b9c9de54104bd** with
$q=(1+b+d/4)^{-N}$. The unit phases on the changed seam are
allowed in the box estimate. Distributing a modulus from
$[q,q^{-1}]$ by site similarity commutes with the diagonal shift
and costs at most $b+d/4$ by the two orthogonal hopping projections.
Thus (4) of the signed estimates gives invertibility on the entire
annulus, including $b=0$. The seam rank in each orientation is
at most $6N^3$ and charge transpose interchanges the two orientations.
The shifted Pfaffians are positive at the real signs, and
$N^3 q\to0$ since $Nd/\log N\to\infty$. The projected trace estimate
in (4) bounds the determinant of shift removal on the radius-two
disk by $\exp(M_*)$ where $M_*=C g^2\epsilon^{-2} n_S$.
The reciprocal root product and the one-divisor calculation of the
cited §4 therefore give on $\Omega_S$
$$
          |p_\eta-p_\xi|\le C N^3 q e^{5M_*/2} p_{\xi,S} .
$$
Applying signed (5) and adding the passing set proves (1).

Let $Z_1$ be the ordinary physical thermal trace, $Z_2$ its partner
with one additional antiperiodic spatial sign and $Z_4$ the trace
with all antiperiodic signs. For $|m|\le1/2592$ outside
$$
 \boxed{-\alpha_*g^2-\beta^{-1/10^9}g^2<m<
                       -\alpha_*g^2+(C_*+1)g^{13/6}}                \tag{2}
$$
we obtain
$$
       0\le 1-Z_\eta/Z_4\le e^{-cN g^{13/6}},\qquad
       0\le\log(Z_2/Z_1)\le 2e^{-cN g^{13/6}} .                     \tag{3}
$$
In the new negative range telescope (1) at most four times and
use $\log(1+b+d/4)\ge d/8$ eventually. At nonnegative mass and
on the lower side use [moving endpoint §1](wilson_moving_endpoint_dec21.md)
at **61755a92a16870e81d197af36a7091dba13e9993**. Its exponent
there dominates the indicated one. The order of the traces follows
by positive transfer with parity on changing one sign as in that
proof. In particular the original thermal estimates of
[moving terminal (2)–(8)](wilson_moving_terminal_dec21.md)
at **0b04f0ca3e2439e368f0245d5e3c797eac3cafa2** now hold throughout
this closed complement under their other hypotheses, including
the observation of all fine temporal links.

## 2. Onsite changes and every mass derivative

In this section use the negative interval including zero in signed (1).
Let $z(x)$ be any complex scalar increment to the bare mass at each
site $x$. Let $L=\sum_{x\ {\rm sites}}|z(x)|$.
Write $J_{2h}^\eta(m+z)$ for the original undivided coefficient
with this onsite change, and $Z_\eta(m+z)$ for the integral of
the empty coefficient. Keep the rows fixed in the mass. Let
$$
 B_h=C_2^h
       e^{-\tau(b+d/2)D}
          \prod_{i\ {\rm rows}}
          \min\left(d_\tau^{-1/2}\|r_i\|_2,
                     \sum_{x\ {\rm sites}}\|r_i(x)\|_2\right),
 \qquad B_0=1 .
$$
The distances and parameters in $B_h$ are computed at the original
real center, for the original list. For some fixed $C_4\ge1$,
$$
 \boxed{\begin{aligned}
 \frac1{Z_\eta(m)}\int\sup_{h,r_i,\tau,z}
       e^{-C_4 L}\frac{|J_{2h}^\eta(m+z)|}{B_h}\,d\mu_{\rm g}
     &\le A_N,\\
 \frac{|Z_\eta(m+z)-Z_\eta(m)|}{Z_\eta(m)}
     &\le A_N(e^{C_4 L}-1).
 \end{aligned}}                                                      \tag{4}
$$

For the proof expand the exponential of the additional
$-\tfrac12\sum_{x\ {\rm sites}} z(x)\lambda(x)^T C\lambda(x)$.
Each order $j$ gives $j$ pairs of unit point rows, and the
absolute sum of scalar coefficients is bounded by
$(C_5 L)^j/j!$ for the fixed color and charge matrices.
Consider any matching of the enlarged row list. Join the two
ends of each added pair at zero length. The result consists of
cycles on added points and paths between original row supports.
The distance between the two original supports at each end
is no larger than the sum along the path by the torus triangle
inequality. Every internal vertex is a **point**, even if one
of the original rows is a sum on many sites. Thus the enlarged
matching has cost at least $D$. Conversely one can match all
added pairs at their own sites, so the two minima agree.
The additional row factors in signed (3) are at most one,
apart from $C_2^j$. The full pointwise supremum in that
inequality pays the entire series at $C_4\ge C_2 C_5$.
Start at $j=1$ for the second line. The expansion is finite
before the scalar majorization and uses no unshifted inverse.

Take a fixed $\kappa>0$ so small that
$2(e^{C_4\kappa}-1)\le1/2$. There is no partition zero on
$L\le\kappa$. For profiles $z_i$ of sum norm at most one let
$\partial_{z_i}$ denote directional differentiation in the onsite
masses at $m$. For every $j\ge1$,
$$
 \int\sup_{\substack{h,r_i,\tau\\z_1,\ldots,z_j}}
 \frac1{B_h}
 \left|\partial_{z_1}\cdots\partial_{z_j}
       \frac{J_{2h}^\eta}{Z_\eta}(m)\right|\,d\mu_{\rm g}
       \le 4 e^{C_4\kappa}(j/\kappa)^j .                            \tag{5}
$$
Apply Cauchy's integral to the normalized coefficient at
$m+\sum_{i=1}^{j} s_i z_i$ on the polydisk with radii $\kappa/j$.
For every boundary argument, the same pointwise envelope from
signed (3) times $2e^{C_4\kappa}/Z_\eta(m)$ bounds the integrand
after division by $B_h$. This justifies taking the suprema
before integration. For constant additive mass use the single
radius $\kappa/N^4$ and replace the last factor in (5) by
$j!(N^4/\kappa)^j$. The full partition derivatives are included.

## 3. The original clock

Use the [construction manifest](../cliff40_20261126/15/b08_bv_current_defect_20261201/construction_manifest.json)
at **a220d46f9b2b9331fda57c727d194036b121e7f4**, $3\mid N$,
$N\ge36$, $\beta=4\log N$, $t=N/3$. The determinant $\widehat\delta_t$
and numerator $P_t$ are those of [Ward secants §§1–3](wilson_ward_secants_dec13.md)
at **4d4076ae3516b42ea1f5d877a5e11deb2d3a573e**.
Keep the full spatial sink, point probe, every clover leaf and
temporal placement, the centered unit difference, both spin halves
and both independent integrations. For some fixed $c'>0$,
$$
 \boxed{\frac{\max(N^9|\widehat\delta_t|,\,N^{10}|P_t|)}{Z_1^2g^4}
               > e^{-c'N g^{13/6}}\quad\Longrightarrow\quad
                        m\text{ lies in (2)} .}                     \tag{6}
$$
In fact on signed (1) each readout uses two point rows at distance
at least $t-2$. The gauge factors are bounded since every link is
unitary. The explicit spatial sums and powers of $g^{-1}$ together
with all displayed weights cost at most a fixed power of $N$.
Apply (4) at $\tau=1$ to both histories. Even with the same onsite
change $z$ in both, their original **undivided** product at $m+z$,
normalized with the two unperturbed partitions $Z_1(m)^2$, has the
upper bound
$$
                     C N^p\exp(2 C_4 L-2(b+d/2)(t-2)).              \tag{7}
$$
Here $p$ is fixed. For inhomogeneous changes use the same two
products of point and sink polynomials, without any translation
of the probe. In particular this bound still decays exponentially
in $Nd$ for $L\le Nd/(24 C_4)$, and for $L\le\kappa$ the actual
perturbed divisor is also allowed at cost four. The remaining
masses outside (2) at $z=0$ use moving endpoint (3). This proves
(6). On signed (1) Cauchy's formula at uniform additive radius
$\kappa/N^4$ also bounds the same weighted **normalized** derivatives
of either determinant of every order $0\le j\le c_6 Nd/\log N$
by $e^{-c_7 Nd}$ for suitable fixed $c_6,c_7>0$. Indeed the
order cost has log at most $j\log(N^5/\kappa)$ since $j\le N$.

For at least half the length of
$$
        (C_*+1)d\le m+\alpha_*g^2\le(C_*+2)d
$$
all four physical functions of [Ward windows (2)](wilson_ward_windows_dec20.md)
at **bbbaba2fed822e000c8d08a82f40391f1cc9a4ad** are nonzero
and finite with absolute log cost at most $C N^4\beta^{-1/500}$.
The interval is in that theorem's disk eventually and has length
greater than $N^{-1}$. Equation (7) gives separate upper bounds
on that subinterval. It does not control $N|P_t/\widehat\delta_t|$.
The B08 regular-mass selection and critical source bound inside
(2) remain open.

## 4. All planes on the upper side

In the exact setup of [physical sources §2](wilson_spatial_physical_dec23.md)
at **d229f49e979bf3233a58ba14cf54a13748bad126**, its (3) now holds
for $-\alpha_*g^2+(C_*+1)g^{13/6}\le m\le1/2592$ with $d=g^{13/6}$.
Here the physical spacing is $a=(36b)^{-1}$, $b=3^j$ the cell
side in that source and $N=36 b^2$. The bound for $k$ equations,
$l$ gluinos with $l-k$ nonnegative even, and $q$ clovers is
$C_{R,k,l,q}(a/d)^{(l-k)/2}\mathcal T(\Phi)$ in the stated joint
test norm there. It retains its ordered equation subtraction and
absolute integral with bounded gauge spectators.

Indeed (2) of the signed estimate gives the absolute comparison
at every spin sign with superpolynomially small error. Equations
(1),(3) above pay the rotation to a second transfer direction.
For its envelope (4) use signed (3) and $m+h_0\ge d$ on the new
negative interval. At $0<m<d$, (4) of the signed estimate applies
at zero tilt since $m\le h_0-3d/4$ eventually. The positive shifted
sign is immediate from the real part. The cost of removing the shift
in the envelope is still $C g\epsilon^{-1} n_S$, by the same
second-resolvent argument with $m-g^2=O(g^2)$ and inverse norm
$4/d$. It is covered by signed (5). At $m\ge d$ use the real part
directly. These are the only mass inputs to the gauge moment
and remaining-row argument of that §2. The estimate on the
six planes gives no nonzero interaction witness or full critical
composite renormalization.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
