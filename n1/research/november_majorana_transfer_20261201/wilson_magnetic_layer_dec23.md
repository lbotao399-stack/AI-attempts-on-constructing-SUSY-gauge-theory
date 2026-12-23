# Two bounds on a Wilson layer containing many temporal intervals

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04. Li Botao, operator. OpenAI
Codex GPT-6 /root, 23 December UTC.
[Task, domains and sequence (1)](wilson_magnetic_cells_target_dec23.md).

## 1. One spatial transfer and genuine time intervals

Transfer along $x$, of period $L$. Its spatial variables
are now the links in true time and $y,z$. Use the neutral
Gauss projection $P_0$, the kinetic convolution $K$, the
lift $W$ and the scalar log weight $\ell$ in
[spatial square §3](wilson_spatial_square_dec23.md) in
this transfer. In particular $W$ has Fock factor on the
auxiliary array only. Put
$$
 G=WK^{1/2}P_0,\qquad T=G^\dagger G,\qquad
 Z_2=\operatorname{Tr}T^L,\qquad \tau=Z_2^{1/(2L)} .
$$
Use the original antiperiodic time among the transverse
signs. In the physical trace insert fermion parity at the
$x$ seam to read $Z_1$. We also have
$$
            \|G\|_{2L}=\tau,\qquad \|W K^{1/2}\|_{2L}\le 2\tau .    \tag{1}
$$
Indeed apply [cylinder transport (2)](wilson_cylinder_transport_dec22.md)
to $x$ transfer, with the second axis true time. The trace
before projection divided by $Z_2$ is at most
$(1-e^{-4cL/\beta})^{-2N^3}\le2$ eventually. This time
the transverse volume is just $N^3$. The Schatten subscript
will always be the actual exponent.

At fixed $x$ let $\sigma$ label intervals of $s$ true times
at a given $(y,z)$, taken from a common grid of disjoint
intervals of this length, $s=d$ or $s=1$. Use the open lifts
away from the periodic seams. Let $J\ge N^2$ with at most
$C_0 J$ intervals in the layer. For plane $p$ let
$$
        X_{p,\sigma}=s^{-1/2}
            \sum_{t\in\sigma\ {\rm times}} R_t F_p(t,x,y,z)/g ,
$$
using the vertical transport back to the first time of that
interval at this site. A common preceding vertical part cancels
in a dot. In proving sums of squares we can first partition
the intervals by residues modulo four in each of $y,z$ and
in the time interval number. This makes the one-step
enlargements disjoint within each class, also for $s=1$.
Use $J$ unchanged in each class. The number of classes is
fixed. The same arguments allow a translated or reflected
grid. In the latter case use the first time of the reflected
interval, since a common endpoint change cancels in the dot.

## 2. Planes inside the layer

For $p=0y,0z,yz$ let $H=\sum_\sigma |X_{p,\sigma}|^2$
be the scalar multiplication on this slice. We claim
$$
                   \| (H/J)^{1/2}G\|_{2L}\le C\tau .                \tag{2}
$$
It suffices to prove this for a disjoint class, then add
the squared estimates using the triangle inequality for
the positive operators $G^\dagger H G$ in Schatten $L$.
Let $w=y$ or $z$ be a spatial leg of $p$, using antisymmetry
to put it first. Repeat the same scalar on every $x$ layer.
For a small fixed $\theta>0$ we have
$$
           \|e^{\theta H/2}G\|_{2L}^{2L}
                         \le Z_2\exp(C L(N^2+J)).                  \tag{3}
$$
Indeed the left side is the $Z_2$ integral tilted by
$\exp(\theta H)$ on all layers. Take $w$ for transfer in
[pressure §§2–4](wilson_magnetic_pressure_dec23.md).
The unprojected trace costs $e^{CV/N}=e^{C L N^2}$.
For arbitrary independent real source vectors on the
selected intervals the real substitution proof of (3)
there uses only disjoint trees on each marked layer,
unchanged directions on the opposite argument and the
two neighboring kernels. Here the $w$ centers have spacing
at least four and the trees are disjoint vertical lines.
When the second axis of $p$ is time the moving bonds can be
in these lines. The Haar substitution is still triangular
by [displacements §2](wilson_spatial_half_dec23.md).
There is no displacement along $w$. The Gaussian integrals
therefore cost at most $(1-4C'\theta)^{-3/2}$ per interval
with $4C'\theta<1$. There are at most $C_0 LJ$ intervals.
This proves (3) with the same true time spin sign and
without a parity comparison on $w$.

Interpolate the Schatten norm of $e^{v\theta H/2}G$ in
the strip $0\le\operatorname{Re}v\le1$, using unitarity
on the imaginary direction. At $v=1/J$, (1),(3) give
$\|e^{\theta H/(2J)}G\|_{2L}\le C\tau$, since $N^2\le J$.
Bound the multiplier $\sqrt u e^{-\theta u/2}$ for
$u\ge0$ to conclude (2). It is important that (3) has
one repeated entire layer in the power, even when only
one layer will be used in a later insertion.

## 3. Planes crossing the layer

Take one of $p=x0,xy,xz$. Fix a real unit root direction
$n$ in the adjoint metric. Use the real flow (2) of
spatial square with the vertical paths of the indicated
interval and weights $s^{-1/2}$ in the other direction
of $p$, zero elsewhere. Use one disjoint class. Denote
its skew derivative for interval $\sigma$ by $D_\sigma$.
All the flows commute since their supports, including
the bonds in their prefixes, are disjoint. For $p=x0$
the prefix may move, but the generator transported along
it is unchanged by the same-axis rotations, as proved
in that §2. A fixed extension to a forest is possible.
On the output of $G$ the action leaves all auxiliary
variables fixed. With self-adjoint generator
$P_\sigma=D_\sigma/(\mathrm i\sqrt\beta)$ we prove
$$
      \boxed{\displaystyle
        \left\|\left(\frac1J\sum_\sigma P_\sigma^2\right)^{1/2}
                                         G\right\|_{2L}
                      \le C\tau .}                                  \tag{4}
$$
All sums here are over the indicated interval labels.
These generators commute strongly by the joint unitary
action. At fixed finite lattice the flow on each used
link is given by the exponential formula with the
original directions, also at complex parameter. On the
range of $G$ the resulting entire continuation agrees
with spectral continuation, as in
[thermal path §§2–3](wilson_thermal_path_dec20.md).
In detail these are circle actions with a common period
$4\pi\sqrt s$ for the unscaled derivative, by the Pauli
generator and the fixed weights. Fourier projection
along each circle and contour translation on the kernel
give the exponential of its frequency. The square-root
convolution has factorial convergence at each finite
cutoff on compact complex sets and $W$ has entire scalar
dependence there, so all these shifted kernels are
Hilbert–Schmidt. One may also make every spectral
comparison first on finite joint frequency boxes.

For real parameters $u_\sigma$ and $R=\sqrt{\beta s}$
we use two estimates, with fixed $c_0>0$ small:
$$
 \begin{aligned}
 \|\exp(\sum_\sigma u_\sigma P_\sigma)G\|_{2L}
    &\le \tau\exp(C N^2+C\sum_\sigma u_\sigma^2)
                      &&(\max_\sigma |u_\sigma|\le c_0 R),\\
 \|\exp(\pm c_0 R P_\sigma)G\|_{2L}
    &\le \tau \exp(C_1 R^2) &&(\text{one interval}).                 \tag{5}
 \end{aligned}
$$

For the first line the imaginary displacements have
size $|u_\sigma|/\sqrt\beta$ before the profile. Thus
every endpoint angle is at most $2c_0$. Use the proof of
[displacements §4](wilson_spatial_half_dec23.md), blob
**bbfbb2833f281bd78eda63d85d04f60faf3fdb1c**, with $P_0$
on every kinetic cut in the auxiliary trace. The scalar
lift ratio costs $\exp(C\sum_\sigma u_\sigma^2)$ on the
half by the second derivative along the imaginary ray.
The remaining kinetic ratios on all $L$ replicas cost
$\exp(C L\sum_\sigma u_\sigma^2)$ in modulus. Choose an
untouched axis $w$ among $y,z$ different from the moving
axis. Every changed kinetic plaquette, including its
vertical prefixes and the restored crossing links, is
contained on one $w$ slice. With the original real
factors restored, transfer along $w$ and use Schatten
Hölder on the true real transfer and operator norms on
those slice multipliers. Parity on the $w$ seam costs
one. The positive trace has the extra antiperiodic sign
on $w$ and costs at most $Z_2\exp(CV/N)$ by the one-seam
calculation of pressure §2. Taking the $2L$th root
proves the first line. No independent scalar bound was
passed through a signed history.

For the second line let $I$ include all spatial bonds
of this $x$ slice in the changed links and their paths
for **one** interval. There are at most $C s$.
In $W$ omit the factors of the scalar lift depending on
these original links. Their product and its reciprocal
at real arguments cost $\exp(C\beta s)$, since only a
bounded number of plaquettes and one auxiliary weight
meet any bond. Its continued product has the same bound
at the indicated argument, by the bounded angles. Call
the remaining multiplication $W_0$. It is independent
of those original coordinates, including in its Fock
part. The direction changes involve only $I$. Before
$P_0$ the reduced half therefore factors into
$K_I^{1/2}$ and the remaining half $W_0 K_{I^c}^{1/2}$,
with all auxiliary variables in the second space.
At real argument its $2L$ norm is at most
$2\tau e^{C\beta s}$ by (1). The ratio of the changed
and unchanged $2L$ norms of the first factor is at most
$e^{C\beta s}$. For the denominator keep the constant
harmonic on each bond, with convolution eigenvalue
at least $e^{-2\beta}$ before its square root. For the
numerator use the Hilbert–Schmidt norm. Its square is
the integral over the real output links of the original
$K_I$ evaluated between the shifted and conjugately
shifted arguments, by analytic continuation of the
kinetic half identity. The transformations can depend
on those real links in this evaluation. Each continued
matrix and its inverse have bounded norm, so each
kernel factor costs at most $e^{C\beta}$. This proves
the ratio bound. Restore the scalar product and
project on the right. This gives the second line of (5).

## 4. The joint frequencies and the large individual frequencies

Write $v_\sigma$ for real simultaneous spectral values
of the $P_\sigma$. We explain why both estimates in (5)
are used. Take $\alpha>C+1$ where $C$ is from its first
line. Define the positive function
$$
 B(v)=\prod_\sigma
      \sum_{\substack{k\in\mathbb Z,\ |k|\le c_0 R\\
                                 {\rm frequency\ tests}}}
                       \exp(k v_\sigma-\alpha k^2).
$$
Expanding and using (5) gives
$\|B(P)G\|_{2L}\le\tau\exp(C_2 J)$, since $J\ge N^2$
and the sum of $e^{-(\alpha-C)k^2}$ is finite.
For any fixed $D>0$ and $|v_\sigma|\le D R$,
the logarithm of that factor is at least
$c_D v_\sigma^2-C_D$. Indeed take $k$ of the same sign,
nearest to $\epsilon |v_\sigma|$ in magnitude, where
$0<\epsilon<\min(1/(4\alpha),c_0/(2D))$, and absorb
rounding by completing the square. The factor is always
at least one. Consequently for
$A(v)=\sum_{\sigma:\,|v_\sigma|\le D R} v_\sigma^2$ one has
$\|e^{c_D A(P)}G\|_{2L}\le\tau e^{C_3 J}$ by multiplying
by the bounded ratio. Interpolate down to power $1/J$
as in §2 to bound $\|(A(P)/J)^{1/2}G\|_{2L}$ by $C_D'\tau$.

For $|v_\sigma|>D R$ use
$$
 \sup_{v>D R} v e^{-c_0 R v}\le C e^{-c_0 D R^2/2}
$$
and the second line of (5) with both signs. Fix
$D>2(C_1+1)/c_0$. This bounds
$\|\mathbf1_{\{|P_\sigma|>D R\}}P_\sigma G\|_{2L}$
by $C\tau$ for **each** interval. Sum their squared
bounds in Schatten $L$ after compressing by $G$ and
divide by $J$. Adding the preceding part proves (4).
A product bound truncated to moderate frequencies alone
would miss a single large frequency. The constants here
are independent of $s,J,N,L$ in the stated range.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
