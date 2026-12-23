# The remaining magnetic plane on a signed Wilson cylinder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
[Input and task](wilson_magnetic_time_target_dec23.md).
Use the physical cylinder of [the static estimate §1](wilson_electric_cylinder_dec23.md)
throughout the mass cap, with spatial periods $L_1,N,N$
in $x,y,z$, true time period $N$, volume $V=L_1N^3$.
Keep the signed normalization $Z_1$, the negative Majorana
exponent and the charge divisor.

## 1. Test in a single slice perpendicular to the long axis

Fix $x,y$ and a rectangle of $m_0$ times and $D$ consecutive
$z$ coordinates, with $m_0,D\le N/2$. Use any rooted tree
in this rectangle and write $R_{t,z}$ for its adjoint
transport back to the root. For real weights
$\sum_{t,z\ {\rm sites}} f_t(z)^2=1$ put
$$
       X=\sum_{t,z\ {\rm sites}} f_t(z) R_{t,z} F_{yz}(t,x,y,z)/g,
                    \qquad H=|X|^2 .
$$
The norm uses the original adjoint metric. The measurement
is on one $x$ slice, although it uses three $y$ slices.
Write $\langle\,\rangle_2$ for the positive thermal reading
in $x$ with its additional antiperiodic sign, retaining the
true time sign. For fixed $q\ge1$ we prove
$$
 \boxed{\begin{aligned}
  |\langle H\rangle|&\le 2\langle H\rangle_2
                       \le C(1+m_0 D/N),\\
  |\langle H^q\rangle|&\le 2\langle H^q\rangle_2\le C_{q,p}
                       &&(m_0D\le\beta^p,\ p\ \text{fixed}).
 \end{aligned}}                                                     \tag{1}
$$
The first inequalities hold because $H^q$ is a nonnegative
gauge-invariant scalar multiplication in the $x$ transfer.
In the physical trace it is tested with parity $U$ where
$-1\le U\le1$, commuting with that transfer. Use
$Z_2/Z_1\le2$ once. No ratio bound for changing the short
$y$ spin is assumed.

## 2. Cost of releasing every site in the short transfer

To estimate a changed partition use $y$ transfer. Its
positive trace with no change of couplings has the additional
antiperiodic $y$ sign as well as those in $x$ and time.
Denote this fully projected trace by $Z_3$ and the trace
**before** the Gauss projection by $Z_{\rm un}$, both
with $N$ powers. We need only
$$
                Z_{\rm un}\le Z_3 e^{C V/N}\le Z_2 e^{C' V/N}.       \tag{2}
$$
The second comparison is the single $y$ seam calculation
of [signed pressure §4](wilson_signed_pressure_dec12.md),
blob **893f67f7d8ca929e450324d9ac63a467876355fd**, in physical
time with the same fixed $x$ seam throughout. The estimate
per changed bond is $24/(1+m)$ and there are $V/N$ such
bonds. Here and below $C,C'$ can change between estimates.

For the first comparison write $Z_l$ for the multiplicity
trace with doubled spins $l_v$ at the $V/N$ sites $v$ of
the $y$ transfer slice, $d_l=\prod_v(l_v+1)$. For **any**
list, $0\le Z_l\le d_l Z_3$. Indeed the extra characters
of the $y$ holonomies are single-slice multiplications in
the $x$ transfer with antiperiodic $x$ spin. Bound each
by its dimension and use Schatten Hölder with $L_1$ powers,
as in [reflection §2](wilson_holonomy_reflection_dec20.md),
blob **c495b304e6ca1cfbb85d00cd29ba7741c63edf5e**.
This bound alone does not sum over all lists.

Use [static sectors (6)](wilson_static_sectors_dec20.md),
blob **3529e4c5c0f9a556957bc9fdd39e1848706df8a7**, with a
moving fundamental. This one-bond estimate uses the
unitary signed spatial shifts, the six incident bonds,
the spin-two Fock cap and the $N$th trace power, unchanged
by the other signs and lengths as in [spin §2](wilson_holonomy_spin_dec20.md).
Write
$$
   q_j=1+j/(216\beta),\qquad
   \Phi_1(l)=\sum_{v\ {\rm sites}}
         \sum_{\substack{12\le j\le l_v\\{\rm doubled\ spins}}}
                                                \log q_j .
$$
At any finite cap on $\sum_v l_v$ maximize
$e^{N\Phi_1(l)/4}Z_l$. If the maximum label $k\ge12$,
(6) there gives a list within the cap with trace at least
$q_k^N Z_l/2$ and loss of at most $2\log q_k$ in $\Phi_1$.
Since $q_{12}^{N/2}>2$ eventually, that contradicts
maximality. Hence for every list, without a cap,
$$
                  Z_l\le 12^{V/N} Z_3 e^{-N\Phi_1(l)/4}.
$$
Summing with the dimension $d_l$ gives (2), since the
one-site sum is at most
$\sum_{j\ge0\ {\rm spins}}(j+1)q_{12}^{-N(j-11)_+/4}\le C$.
There is no union bound requiring $L_1$ to be polynomial.

## 3. Real sources on many disjoint rectangles

In **each** $x$ slice take the same translates of the
test of §1. Use $y$ centers at $2+4j$ for
$0\le j<N/4$, and disjoint intervals of lengths $m_0,D$
starting at multiples of those lengths in time and $z$.
Let $\sigma$ enumerate all these translated tests, including
their $x$ coordinates. Their number $B_0$ obeys
$$
   B_0=L_1(N/4)\lfloor N/m_0\rfloor\lfloor N/D\rfloor
                          \ge V/(16m_0D).
$$
For arbitrary fixed real root vectors $u_\sigma$ let
$Z_2(u)$ insert $\exp(\sum_\sigma u_\sigma\cdot X_\sigma)$
in the undivided $Z_2$. For these open-color components
choose the indicated representatives of the roots.
We prove
$$
           |Z_2(u)|\le Z_{\rm un}
                 \exp(C\sum_{\sigma\ {\rm tests}} |u_\sigma|^2).    \tag{3}
$$

In $y$ transfer fix the crossing links to identity except
at the exterior seam. This is valid here even for a fixed
choice of root vectors: start at the first layer and
transform the site variables successively. Each vector is
rotated by the corresponding site transformation, independent
of the transformed transverse arrays. Keep those transformed
vectors fixed in the estimate and integrate the original
crossing variables afterwards. Equivalently average the
vectors independently over their rotation orbits first.
For (3) the latter averaging preserves the integral, since
the roots are disjoint and the original measure is gauge
invariant. The exterior holonomy gives the neutral projection
and the periodic $y$ spin inserts parity, both of norm one.

Apply the [spatial change (1)](wilson_spatial_half_dec23.md)
on each marked $y$ layer with the single spatial direction
$z$ and weights $f_t(z)u_\sigma$. The rectangular trees
are disjoint on this layer. The other bonds stay fixed.
The change is triangular on their forest, including when
the two endpoints of a moved bond use different roots.
In the notation there, with $d_e$ the sum of the endpoint
lengths,
$$
                 \sum_{e\ {\rm changed\ bonds}} d_e^2
                              \le4\sum_\sigma |u_\sigma|^2
$$
over all layers. Change the two kinetic arguments on the
marked side of the outgoing and incoming kernels with
opposite real parameters $s/(2\sqrt\beta)$ and
$-s/(2\sqrt\beta)$. The log derivatives at zero give
the source exactly by [spatial square (3)](wilson_spatial_square_dec23.md).
The full source at $s=1$ requires two corrections.

* For the spatial scalar take (4) of
  [the series](wilson_spatial_series_dec23.md), blob
  **231ebbe718aedc163c38027c0d49df9a310d80d5**. Its norm
  costs at most $\exp(C\sum_e d_e^2)$, since the opposite
  first derivatives cancel. At every real $s\in[0,1]$
  all the rotation factors are unitary. The second
  derivative bound therefore has **no smallness restriction**
  on the vectors. The full lift evaluates its Fock factor
  on the unchanged auxiliary links.
* For one log kernel change $L_e(s)$ on a crossing use
  $L'_e(0)-L_e(1)=-\int_0^1(1-s)L''_e(s)\,ds$.
  Each term of $L''_e$ splits into a product of bounded
  functions of the two respective real slices with summed
  products of suprema at most $C d_e^2$. Indeed expand the
  two-dimensional trace across the cut. Each derivative
  contributes a generator divided by $2\sqrt\beta$, the log
  has a single factor $\beta$, and unhit rotations have
  norm one. Each transported generator stays on its own
  slice. This gives the same bound after integration in
  $s$. Expand the exponential of the sum of these remainders
  with factorial denominators. The sum or integral of
  products of the scalar norms is at most
  $\exp(C\sum_e d_e^2)$. In particular this step does not
  bound a scalar inside a signed history by its supremum.

Split the kinetic kernels as in series §4. With $W$ the
real spatial lift each changed half is $C_c W K^{1/2}$
or its adjoint, where $C_c$ evaluates at the indicated
real change and is unitary by triangular Haar invariance.
Its unrestricted Schatten $2N$ norm is exactly
$Z_{\rm un}^{1/(2N)}$. Apply Hölder to the $2N$ halves
and the separated bounded multipliers, then sum the two
corrections. This proves (3). Both corrections involve
only real unitary rotations even at arbitrarily large
source. Thus their quadratic bounds hold on the whole
Gaussian integration region below.

## 4. Recovering one positive measurement

Fix $0<\theta<1/(4C)$ with $C$ from (3), enlarged if
needed. For $0<s\le1$ insert on every rectangle the factor
$1+s\exp(\theta H_\sigma)$ in $Z_2$, giving $Z_2[s]$.
Expand subsets and give each occupied rectangle an
independent centered three-dimensional real Gaussian
$u_\sigma$ of covariance $2\theta$ times the inverse
adjoint metric. Its exponential reading at $X_\sigma$
is $e^{\theta H_\sigma}$. At finite volume all these
operations are absolutely integrable before estimating.
By (2)–(3), with $A=(1-4C\theta)^{-3/2}$,
$$
                   Z_2[s]\le Z_2 e^{C'V/N}(1+s A)^{B_0}.
$$

Return to $x$ transfer. All logarithms of the inserted
factors on one slice sum to a bounded self-adjoint
multiplication $B$ there. With $T$ the original positive
projected transfer, $Z_2[s]=\operatorname{Tr}
(e^{B/2}T e^{B/2})^{L_1}>0$. The log trace with $B$
replaced by $vB$ is convex for real $v$, by interpolation
of $\|T^{1/2}e^{vB/2}\|_{2L_1}$ as in
[patches §1](wilson_electric_patches_dec23.md).
Its derivative at zero is the sum of the single-slice
log readings. By translations and the lower count for
$B_0$,
$$
 \boxed{\displaystyle
       \left\langle\log(1+s e^{\theta H})\right\rangle_2
                         \le A s+C''m_0 D/N .}                      \tag{4}
$$
The left side is a genuine positive slice measurement.
Use $s=1$ for the first line of (1). For $m_0D\le\beta^p$
take $s=N^{-1/2}$. On $\theta H\le(\log N)/2$, the
logarithm dominates $s e^{\theta H}/2$, giving bounded
moments of every fixed order on that range. On the
complement it dominates $\log 2$. There $H\le C\beta m_0 D$
by Cauchy–Schwarz and compactness, so its $q$th moment on
the complement is at most
$C_q(\beta m_0D)^q(N^{-1/2}+m_0D/N)\to0$.
This proves (1). The surface error is used **after**
dividing by the number of copies.

## 5. Consequence for the missing time sum

Take $m_0=b$, $D$ fixed, a vertical time spine and the
straight $z$ paths at the destination times, with a
spatial profile supported on the $D$ sites and a constant
time profile divided by $\sqrt b$. By (1) the dot reading
is bounded by $C(1+bD/N)$ times the spatial squared norm.
At each fixed $D$ the upper limit has the same constant,
independent of $D$. The same argument works for a root
in the interior of the interval. Apply the positive
geometric sum in [plane §3](wilson_magnetic_plane_dec23.md)
in **true** time, retaining the original physical spin.
It follows that for the magnetic plane $yz$,
$$
              \limsup_N\|M_f\|_{-1}\le C\|f\|_2                    \tag{5}
$$
on every fixed finite $z$ line through the spatial origin.
This includes a single site. Hence plane §4 applies to
every fixed displacement, with unchanged growth bound.
The proof of [errors (2)](wilson_magnetic_errors_dec23.md)
uses only this single-site bound for the second endpoint.

Now repeat [the time proof (3)–(4)](wilson_magnetic_time_dec23.md)
with $p=yz$. The equations, at most linear harmonic
remainder and spatial reflections use no extra spin ratio.
To remove the constant in its §3, average on $D$ consecutive
sites of the $z$ line, using (5) instead of the plane
estimate. This costs $C/\sqrt D$ for the measured array
and the particular solution. First send $N$ and then $D$
to infinity. The positivity and spectral conclusions
of its §4 follow unchanged. Thus both (1) and (2) of
the time proof, and its final inverse-energy tail, extend
to **all three** magnetic planes on the cylinders. No
argument here compares the two short spatial spin choices
by a volume-independent ratio.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
