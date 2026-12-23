# Local clover products in physical subvolumes of the thermal lattice

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Use [the actual law and four-space sequence](overlap_edge_target_dec23.md).
The estimates here hold for all $0\le m\le1$.

## 1. The coefficient

For two positive planes $p,q$ and a fixed fine offset $z$, let
$T_z(v)$ be the adjoint transport to $v$ from $v+z$ along the
translate of any fixed path. Put
$$
            J_{pq,z}(v)=
             \frac{F_p(v)\cdot T_z(v)F_q(v+z)}{3g^2}.
$$
The dot is the original adjoint metric. For real momentum
$k\in[-\pi,\pi]^4$ put $u_\mu=4\sin^2(k_\mu/2)$ and
$u=\sum_{\mu\ {\rm axes}}u_\mu$. For $p=\rho\sigma$ let
$$
    c_{p,i}(k)=
       2\mathrm i\cos(k_\rho/2)\cos(k_\sigma/2)
       [\sin(k_\rho/2)\delta_{\sigma i}
                         -\sin(k_\sigma/2)\delta_{\rho i}],
$$
where $i$ labels an edge direction and the deltas are the
Euclidean coordinate metric entries. The coefficient is
$$
 K(p,q;z)=\int_{[-\pi,\pi]^4}
    e^{\mathrm i k\cdot z}
       \frac{\sum_{i\ {\rm axes}}\overline{c_{p,i}(k)}c_{q,i}(k)}
            {u}\ \frac{d^4 k}{(2\pi)^4}.                            \tag{1}
$$
Take zero at the isolated zero of $u$. The coefficient is real
and even in $z$. At zero displacement it vanishes for $p\ne q$:
a shared direction leaves two distinct sines odd in their own
coordinates, and disjoint planes have zero numerator.
For any positive plane
$$
 K(p,p;0)=\int_{[-\pi,\pi]^4}
      \cos^2(k_\rho/2)\cos^2(k_\sigma/2)
                    \frac{u_\rho+u_\sigma}{u}\frac{d^4k}{(2\pi)^4}
                       \ \in(0,1/2).                              \tag{2}
$$
The unfiltered integral is $1/2$ by permutation symmetry and the
loss is strictly positive on an open set.

For bounded weights $|w_v|\le1$ supported on any fixed physical
box, uniformly over such deterministic weights,
$$
    \left\|a^4\sum_{v\ {\rm sites}}w_v[J_{pq,z}(v)-K(p,q;z)]
               \right\|_{L^h(\mathbb P_m)}\longrightarrow0
                                \qquad(1\le h<\infty).             \tag{3}
$$
The analogous sum with $|J_{pq,z}|$ has bounded norms, for fixed
$z$. We also use (3) for $\beta E_f$ at each fixed plane and
offset with coefficient $3/4$. There is no requirement that the
sites in the box exhaust a fixed fraction of the torus.

## 2. A quadratic tilt through the open-box comparison

Use [open boxes (1)–(3)](open_box_pressure.md),
blob **6a3ef2023650ae51c84dc03caecc0b97e092f962**,
and [local Wilson (1)–(3)](running_local_wilson_law.md),
blob **7f433d049d39cf1f46d652bf4a3da28cbb80682c**.
Their pure gauge estimates use the interval of logarithmic
couplings here: their bounds use only $\beta\to\infty$,
$L=\lfloor\beta^{1/32}\rfloor\ll N$ and those displayed powers
of $\beta$. We supply the extension to an unbounded quadratic
observable and smaller regions.

Let $S_0=\sum_{v\ {\rm sites}}w_v J_{pq,z}(v)$ for real weights,
and use $\mathbb P_{\rm g}$ for the pure gauge probability.
Retain only translates of the full bounded neighborhood of each
observable lying inside a box, using all translations of the
partition with equal weight. The retention frequency $p_L$ is
site independent and $1-p_L\le C/L$. Thus the full sum is the
average of the retained sums divided by $p_L$. Jensen bounds
$\mathbb E_{\rm g}e^{t S_0}$ by the average of the corresponding
exponential tests at $t/p_L$. Boundary terms of unbounded size
have not been dropped.

For either sign of sufficiently small fixed real $t$, the tilt on
one box is bounded in log absolute size by at most one quarter
of $\beta$ times the internal deficit sum. This follows by the
clover formula, $2|a b|\le a^2+b^2$, orthogonal transport and
bounded face incidence. Drop the crossing gauge factors after
dividing each by its maximum. An open box with at least one chord
above $\beta^{-2/5}$ then costs at most $e^{-3\beta^{1/5}/8}$.
On the other boxes use the rooted tree chart with logs of size
at most $d_0=C L\beta^{-2/5}$. The log error in the gauge and
tilt upper bounds is at most $C L^4(\beta d_0^3+d_0^2)$ per box.
Indeed the normalized transport differs from identity by at most
$C d_0$, and each clover differs from its linear term by at most
$C d_0^2$, before its physical factor. Each bad box integral
divided by the tilted Gaussian one is exponentially small in
$\beta^{1/5}$ by restricting its off-tree logs to radius
$\beta^{-1/2}$, at cost at most $C L^4(1+\log\beta)$ in minus
the log. With the open-box lower comparison this gives an
upper log error at most $C V\beta^{-1/40}$ relative to the
normalized projected Gaussian exponential test.

In the open Gaussian use the orthogonal projection of independent
standard normals onto the range of the oriented curl in each
color, extended by zero on crossing faces. This is the law of the
scaled linear curl in the open charts. With the signs fixed
by $T_i=-\mathrm i\sigma_i/2$, write the small link logarithm as
$-\mathrm i X^i\sigma_i$ with Pauli matrices $\sigma_i$.
Each $F_p^i/g$ linearizes to the arithmetic mean of the four
oriented $\sqrt\beta$ curls in these coordinates, since
$2/g=\sqrt\beta$. In Fourier space the forward curl has
multipliers $e^{\mathrm i k_\rho}-1,e^{\mathrm i k_\sigma}-1$.
The leaf average multiplies both by
$(1+e^{-\mathrm i k_\rho})(1+e^{-\mathrm i k_\sigma})/4$.
This gives exactly $c_{p,i}$ in (1).

Before projection the retained quadratic form has bounded
operator norm by fixed incidence and squared Hilbert–Schmidt
norm at most $C V$. The same bounds hold after projection.
For real symmetric matrix eigenvalues $s_i$ in that range the
log moment after centering is
$$
 \sum_{i\ {\rm eigenvalues}}
   [-t s_i-\tfrac12\log(1-2t s_i)]\le C V t^2
$$
for sufficiently small $|t|$, absorbing $1/p_L$ in the matrix.
The periodic and open projections differ by rank at most $C V/L$
and operator norm at most one, by deleting crossing face
coordinates as in the exponential comparison in local Wilson.
The error in the mean is at most $C V/L$ by the trace bound,
including the sites missed by retention and the factor $1/p_L$.
The periodic curl projection symbol is the curl times its
adjoint divided by $u$, zero at zero. Its mean per translate is
the grid sum of (1), tending to that integral by boundedness and
continuity off zero. For $\beta E_f$ the corresponding multiplier
is the single forward curl, with squared component mean $1/2$
and the three colors times $1/2$ giving $3/4$. The finite grid
mean is used first, leaving the grid-to-integral error times the
number of positions in the **support**.

## 3. Original law and joint tests

Write $M_N$ for the weighted periodic Gaussian mean before the
grid limit. We have proved for $|t|\le t_0$, uniformly in the
weights,
$$
       \log\mathbb E_{\rm g}e^{t(S_0-M_N)}
                    \le C V(t^2+\beta^{-1/40}).
$$
Here the subscript on $M_N$ denotes cutoff, with no relation
to the derivative order of the test. Since $V a^4=d^4$, use
$t=\pm c\epsilon/d^4$ to bound a fixed small deviation
$\epsilon$ of $a^4(S_0-M_N)$. The exponent is at most
$-c'\epsilon^2 V/d^8$ for sufficiently large cutoff because
$d^8\beta^{-1/40}\to0$. Transfer by Cauchy–Schwarz and
[corner pressure (1)](overlap_corner_pressure_dec19.md),
blob **c803fd944a22911d4191ad468db5e5b9b25425d4**.
Its squared density log cost is at most
$C V(1+\log\beta)^{33}\beta^{-3/2}=o(V/d^8)$ uniformly for
all these masses. On the exceptional set the scaled sum is at
most $C\beta$ on each fixed physical support. This proves (3)
in every finite power, also for complex weights by separating
real and imaginary parts. The absolute version follows by
bounding by fixed translates of the scaled face energies.

For finitely many independently summed pairs, their weighted
product with factors $a^4$ per pair may therefore be replaced
by the product of the constants (1) in $L^h$, with error tending
to zero. This also holds for a joint test in the physical
positions, uniformly on the $C^M$ ball of the target. To see
this, use finitely many fixed physical subboxes and evaluate
the test on their corners. For this finite step function use
(3) and Hölder. The uniform approximation error costs at most
the mesh times the first derivative norm times the product of
the absolute sums just bounded. First send the cutoff to its
limit and then the mesh to zero. Riemann quadrature on the
resulting constants gives one Lebesgue four-volume per pair.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
