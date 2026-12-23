# A transverse bound for long time sums of a spatial Wilson clover

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
and C18 at D01–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December UTC. [Target](wilson_magnetic_time_target_dec23.md).
Use [transport (1)–(6)](wilson_magnetic_transport_dec23.md)
and its two physical domains, with the same $h=1/\beta$.

## 1. One clover plane, unbounded support in three coordinates

Denote by $i$ a spatial axis and $j'$ a different spatial
axis. On the cube choose any such axes. On the cylinder
take $i=x$ along the long direction. In the hyperplane
of fixed coordinate $i=0$ choose at every physical time
a spatial tree in the remaining two directions rooted at
the same spatial site $o$. Start at time zero, follow time
at $o$ and then the tree on the destination slice to the
spatial site $y$. Let $R_{t,y}$ transport to that initial
root. Take real profiles $f_t(y)$, a fixed real unit root
color $n$, and $1\le m_0\le N/2$. Then
$$
 \boxed{\displaystyle
 \left|\left\langle
       \left(\sum_{\substack{0\le t<m_0,\ y_i=0\\
                        {\rm times,\ spatial\ sites}}}
       f_t(y)n\cdot R_{t,y} F_{ij'}(t,y)/g\right)^2
                                      \right\rangle\right|
               \le C\sum_{t,y\ {\rm allowed\ sites}}f_t(y)^2.}      \tag{1}
$$
Here the whole square is inside the physical signed vacuum
average. In particular the constant is independent of the
time span and the spatial aperture. This proof uses **one**
changed hyperplane in a rotated transfer.

## 2. A half at the physical spatial seam

Transfer along $i$ with length $L$ ($N$ on the cube and
$L_1$ on the cylinder). The transverse spin in true time
is antiperiodic. The positive trace with spin antiperiodic
also along $i$ is $Z_2$. Retain the exterior fermion parity
of norm one to read $Z_1$, as in
[spatial physical tests §2](wilson_spatial_physical_dec23.md).
Use the actual coherent lift $W$ and kinetic kernel $K$
for this transfer. The spatial lower bound $1+m$ and
the lift constants apply also with the fixed transverse
sign. Use [spatial displacements (1)–(2)](wilson_spatial_half_dec23.md)
on that single transverse slice, with generators from the
$j'$ profile. Thus the positive bonds changed are parallel
to $j'$, and the paths in their directions use the physical
time spine and then the two-dimensional tree. Write $d_e$
for the sum of the two endpoint covector norms as in that
formula, $\zeta=c+{\rm i}u$ for the argument, and $P_0$
for the neutral Gauss projection in this transfer.

For $\max_e |u| d_e\le1$,
$$
       \|C_\zeta W K^{1/2}P_0\|_{2L}
        \le C Z_2^{1/(2L)}
          \exp(C\beta u^2\sum_{e\ {\rm bonds}} d_e^2).              \tag{2}
$$
Here are the aspect ratio details of
[the spine calculation §§2–3](wilson_spatial_spine_dec23.md).
The real part $c$ is removed by the same triangular
substitution. Bound the scalar ratio of the enlarged spatial
lift first. Expand the $2L$ norm power of the remaining half.
Both halves meeting across each kinetic transition have
neutral projections. Consequently **all** crossing links
have Haar measure and there are no heat densities. In this
auxiliary trace the signs are antiperiodic on both $i$
and physical time. Each continued plaquette ratio has its
real part estimate (3) of the spine calculation with $L$
in place of $N$ for the replica count.

On each replica set the physical time spine links to one
by the rooted site rotations of that §3. None of the
$j'$ bonds is in a spine. The ratios are unchanged by
the simultaneous rotations off the roots, including those of
the intervening $i$ links. The rotations exist since the
spine fits in an open physical time interval. The remaining
ratios lie on individual physical time slices. In transfer
in physical time each spine transition now has $L$ released
sites, one for each value of coordinate $i$. By
[cylinder transport (2)](wilson_cylinder_transport_dec22.md)
with the second spin sign antiperiodic, or reflection (1)
in the cube, the $N$th trace power on this space is at most
$$
              Z_2(1-e^{-4c_1 N/\beta})^{-2L}
$$
for a fixed $c_1>0$. This uses the isotypic dimensions and
the independent geometric series on the $L$ sites. There
is no restriction to polynomial $L$. Apply Schatten Hölder
around the true time circle with exponent $N$, keeping the
ratio suprema as scalar multiplications. Take the $2L$th
root **before** bounding the extra factor. It is at most
$(1-e^{-4c_1N/\beta})^{-1}\le2$ even when the length has
no prescribed upper bound. Restoring the lift ratio proves
(2).

Normalize the profile to counting norm one. In the two
neighboring $i$ kernels change the central argument by
$\zeta=s/(2\sqrt\beta)$ and $-\zeta$ in the outgoing
and incoming kernels respectively. The $i$ gauge can be
fixed on those two transitions. Only the central slice is
marked, so after splitting the kernels the two kinetic cuts
can use the neutral projection on the exterior side. Indeed
the unmarked exterior commutes with all site rotations and
retains the neutral projection. Retain the real spatial lift
by the scalar correction [series (4)](wilson_spatial_series_dec23.md).
On $|s|\le1$ this correction costs a bounded factor by
$\sum_e d_e^2\le4$. Apply (2) on the two marked halves,
the neutral norm $Z_2^{1/(2L)}$ on every other half and
divide by $Z_1$. The normalized analytic expression is
bounded by $C Z_2/Z_1\le2C$ on the disk. Its second derivative
at zero is bounded by Cauchy's formula.

By [spatial square (3)](wilson_spatial_square_dec23.md) with
$i$ as the transfer direction that derivative equals the
reading in (1) plus the two log-kernel Hessians with their
factor $1/(4\beta)$. Each Hessian term is a bounded number
of multiplication terms with total coefficient cost at
most $C d_e^2$ after scaling. In true time gauge on the
interval, all temporal prefixes disappear. These are then
only bounded spatial multiplications on **one** true time
slice apiece, including the two $i$ links in the corresponding
plaquette. Their signed expectations cost their suprema by
the neutral true time transfer with real spatial centering.
This proves (1). We have not taken an absolute Pfaffian
comparison at the spatial seam.

## 3. Time summation in the adjoint spectrum

Return to physical time transfer and the notation of
transport §1. For a spatial profile $f$ on $y_i=0$ let $M_f$
be the vector of magnetic multiplications
$\sum_y f(y) R_{0,y} F_{ij'}(0,y)/g$ from neutral to the
joint singlet with a free adjoint at $o$. Use a common
spatial tree translated in time. Work first with fixed
finite support and real coefficients. Its moments
$$
            \langle M_f,\mathcal R^s M_f\rangle_w
              =\sum_{\alpha,\nu\ {\rm states}}
                      w_\nu r^s |(M_f)_{\alpha\nu}|^2
$$
are nonnegative and equal the dot readings joined by the
straight line of length $s$ at $o$. This is
[the electric tail (2)](wilson_electric_tail_dec22.md)
at zero interval width. The coincident product is ordinary
multiplication. Sum (1) over three root directions with
constant time profile divided by $\sqrt{m_0}$, taking
$m_0=b$. It follows that
$$
 \sum_{\alpha,\nu\ {\rm states}} w_\nu |(M_f)_{\alpha\nu}|^2
 \left(1+2\sum_{\substack{1\le s<b\\{\rm positive\ lags}}}
                                  (1-s/b)r^s\right)
                        \le C\|f\|_2^2 .
$$
Fix $0<\kappa$ less than half the adjoint log-trace gap
coefficient in transport §1. On $0\le r\le1-\kappa h$
the parenthesis dominates
$(1-r^{\lfloor b/2\rfloor+1})/(1-r)$ and $b h\to\infty$.
In the restricted spectral norm
$$
       \|M\|_{-1}^2=
       \sum_{\substack{\alpha,\nu\ {\rm states}\\r\le1-\kappa h}}
                \frac{w_\nu |M_{\alpha\nu}|^2}{1-r}
$$
we conclude
$$
                      \|M_f\|_{-1}\le C\|f\|_2 .                   \tag{3}
$$
On the omitted range use the exponentially small moments
through $N/2$ from transport §1. No denominator is used there.

## 4. Moving the base of the adjoint

For a fixed spatial site $y$ at path distance $d$ from $o$,
let $M_y$ be its $F_{ij'}/g$ transported to $o$ by that
path. The distance denotes the length of the actual path.
We claim
$$
                      \limsup_N\|M_y\|_{-1}\le C(1+d).              \tag{4}
$$
For this let $M$ be the same clover at its own root $y$.
Use (3) there first. Let $O$ denote the transport to $o$.
Choose smooth $0\le\chi(r)\le1$
equal to one on $[1/2,1-\kappa h]$, supported in
$[1/4,1-\kappa h/2]$. Put
$
     L=\frac{\chi(\mathcal R)}{1-\mathcal R} OM,\qquad
     E=\langle L,OM\rangle_w .
$
The multiplier is extended by zero near $r=1$. The discarded
lower ratios already cost at most $2\|OM\|_w^2$ in the
square of the norm in (4), bounded by the local patch
moment at the origin. The multiplier has compact support
in $\log r$ with two derivatives polynomial in $1/h$.
It preserves (1) of transport by Fourier inversion
as in [energy §1](wilson_electric_energy_dec22.md).
We have
$$
       \mathcal D(L)\le E,\qquad h\|L\|_w^2\le2E/\kappa,\qquad
       \mathcal D(O^\dagger L)\le C(1+d)^2E+\mathfrak e_N
$$
by transport (2). Also $O^\dagger L$ is a column into the
one-adjoint sector at $y$. Pair it with $M$ on $r\le1-\kappa h$
by Cauchy–Schwarz with weights $1-r$ and its reciprocal.
The part above the threshold, including the negative part
of the energy of $O^\dagger L$, is negligible by the adjoint
trace estimate of transport §1 for both columns. Thus
$$
       E\le \|M\|_{-1}
              \sqrt{C(1+d)^2 E+\mathfrak e_N}+\mathfrak e_N.
$$
This proves (4). The constants in the upper limit are
independent of each fixed spatial displacement.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
