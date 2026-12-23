# Overlap pressure and box comparison without an upper volume cutoff

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the thermal inputs, smears and gauge weight](overlap_thermal_rows_target_dec23.md)
and [the same-action series](overlap_thermal_rows_series_dec23.md)
through **75e2463193c3743cc6b061f487b94ad21a6d604b**.
The earlier pressure estimates require $\beta/\log N$ bounded
below. Here we take
$$
  b=3^j,\quad a=(32b)^{-1},\quad
  \beta=\frac{3}{\pi^2}\log(1/a)+\xi e^{-(32b^2)^8},\qquad
  a\beta^{-1/10}\le m\le1,\quad N=32\cdot3^i,\quad i\ge j .          \tag{1}
$$
There is **no upper bound on $i$**. In particular the cutoff
and mass are held fixed when increasing $i$. We use only
$|\log m|\le C\beta$ of the lower mass condition in this
pressure comparison. The denominator is the original $Z_m$.
We first pay for the transition from a matched torus to all
larger tori, including local changes of probability on a box.

## 1. Cutting a determinant with a boundary cost

Write $V=N^4$, $\ell=1+\log\beta$, $s=\ell^{33}\beta^{-3/2}$,
$\omega=s^{1/4}$ and use the Hermitian matrix
$M=\Gamma D_m$ and $f(x)=\omega^6/(x^2+\omega^2)^3$ of
[the filter (2)–(4)](overlap_spatial_filter_dec22.md),
blob **fab514213ca0ba8c9ecff284d84b747e0d55108b**.
The singular values of $M$ lie in $[m,1]$. In particular
$\log p_m=\operatorname{Tr}\log|M|/2$. Consider the integrals
$$
 Z_N(q,\theta)=\int p_m^q e^{\theta\operatorname{Tr}f(M)}
                  \prod_{p\ {\rm faces}}e^{-\beta E_p}w(U_p)\,dU,
              \qquad 0\le q\le2,\quad 0\le\theta\le1 .
$$
Here $dU$ is product probability Haar. The removed constant
$e^{6\beta V}$ is identical in all comparisons at side $N$.
In particular $Z_N(1,0)/Z_N(0,0)=Z_m/Z_{\rm g}$.

Take an integer $c_0\ge0$ fixed and cube side $n=16\cdot3^{j+c_0}$
with $i\ge j+c_0$, so $N/n$ is an even integer. Write
$k=\lceil\beta^2\rceil$. Use the [November Wilson sign and
gap](overlap_thermal_rows_target_dec23.md) in the filter's
finite sum (4) with terms of order $0,\ldots,k-1$. The
resulting Hermitian $M_0$ has range at most $2k-1$ and
$\|M-M_0\|\le C e^{-c k}$. In each cube keep only sites at
distance at least $3k$ from its faces. Compress $M_0$ to
these sites. All entries of this compression $M_{\rm in}$
use just interior links of the cube, meaning links with both
ends in the cube. A seam is put at a tile cut. A change of
its location is a diagonal sign conjugation.

Define the open integral $Z_{\rm box}(q,\theta)$ using only the
interior links, all plaquettes internal to the cube and the
trace of
$$
        h(x)=\tfrac q2\log\max(m/2,\min(|x|,2))+\theta f(x)
$$
on $M_{\rm in}$ in the exponent. This is a bounded, positive
weight on the interior gauge support. The clip in this
comparison integral specifies it even without an extension
of the interior links. For a tile of a full supported field
$\operatorname{Re}D_m\ge m$ and
$\operatorname{Re}(\Gamma M_0)\ge m/2$ by the uniform error.
Compression preserves the latter inequality since $\Gamma$
is site diagonal. The clip therefore does nothing to the
retained singular values. In any case $h$ has total variation
at most $C\beta$ on the whole line and Lipschitz constant
at most $C(m^{-1}+\omega^{-1})$. By eigenvalue perturbation
and interlacing,
$$
 \left|\operatorname{Tr}h(M)-
          \sum_{Q\ {\rm tiles}}\operatorname{Tr}h(M_{\rm in,Q})\right|
    \le C V\left[(m^{-1}+\omega^{-1})e^{-c k}
                                    +\beta k/n\right]
    \le C V\beta^3/n .                                                \tag{2}
$$
Indeed the removed dimension is at most $C V k/n$. The
remaining principal submatrix is the indicated direct sum.
Its eigenvalue counting function differs from that of $M_0$
by at most the removed dimension. Integrating against the
variation of $h$ and accounting for its constant limit at
infinity gives (2). There is no bulk price $1/m$ in the
rank term.

## 2. Joining the open boxes on the original gauge support

For every such $N$,
$$
 \boxed{\displaystyle
 \left|\frac{\log Z_N(q,\theta)}{V}
       -\frac{\log Z_{\rm box}(q,\theta)}{n^4}\right|
                                  \le C\beta^3/n .}                  \tag{3}
$$
The upper bound follows from (2) by dropping the seam factors
$e^{-\beta E_p}w(U_p)\le1$ and integrating the cut bonds.
For the lower bound the support restriction in
[the original smooth product](gauge_weight.md),
blob **b48862a87ad76d1e70707bb647f582671a73238f**, matters.

Record every bond tangent to a boundary face in that face.
Partition the compact link group into finitely many measurable
bins of small fixed chord diameter $\epsilon$. Retain a
single joint bin of all recorded variables of maximal open
integral. Its mass fraction is at least $e^{-C_\epsilon n^3}$
by the number of possible arrays. In each axis reflect every
other tile, independently drawing the retained array and
interior from the same restricted integral and reflecting
the entire draw. Reflection here permutes vertices and takes
the inverse of a reversed bond. The open integrals are
invariant under these reflections. Indeed the spin unitary
$\Gamma\gamma_\nu$ reverses just $\gamma_\nu$ under conjugation
and reverses $\Gamma$. The reflected covariant difference
changes sign in that axis, while the Laplacian is unchanged.
Thus $H_0$ transforms by the combined site and spin conjugation,
$H=\Gamma H_0$ by conjugation with an additional minus sign.
The truncated sign is odd and
$M_0=(1+m)\Gamma/2+(1-m)\operatorname{sign}_k(H)/2$
has the same extra sign. Compression respects the reflection
and $h$ is even. The gauge weight uses an inversion-invariant
central function. This argument only involves internal paths
away from the thermal seam.

At two facing boundaries the reflected tangential links
therefore agree within $\epsilon$ in the same orientation.
The even number of tiles gives this fact also across the
periodic closure. Integrate each seam bond over the ball of
radius $\epsilon$ about the identity, at cost $e^{-C_\epsilon}$
per bond. On a face crossing one seam the two tangential
links occur with opposite orientations, and the other two
are in that ball. A face crossing two seams has all four
links in the ball. Hence the product is within $4\epsilon$
of one. Take $\epsilon$ so small that $w$ is bounded below
by a positive constant there, possible since $w(1)>0$.
The price per crossing face is at most $C+\beta\,2$
in the negative logarithm. There are at most $CV/n$ seam
faces and seam bonds. Together with (2) this proves the
lower bound. In particular this argument never glues arbitrary
open fields by assuming the collar strictly positive everywhere.

## 3. Global and marginal entropy

Write $\mathbb P_{\rm box}$ and $\mathbb P_{{\rm g},{\rm box}}$
for the open probabilities at $(q,\theta)=(1,0),(0,0)$.
For a single cube $Q$ with internal-link marginal
$\mathbb P_m|_Q$, the relative entropy satisfies
$$
 \boxed{\displaystyle
 D_{\rm KL}(\mathbb P_m|_Q\Vert\mathbb P_{\rm box})\le C n^3\beta^3 .} \tag{4}
$$
For the product of the open probabilities on all cubes and
independent seam Haar, use (2), the upper bound one on each
seam factor and (3) to bound the log density of $\mathbb P_m$
by $C V\beta^3/n$ on its support. Its expectation bounds the
sum of all tile marginal divergences by the chain rule and
nonnegativity of the divergence to the product of marginals.
Each contribution is the same by translations with restoration
of the spin seam. Divide by $V/n^4$. The same proof for a
translated tiling covers any prescribed location of the cube.

Compare (3) at $N$ and $2n$. On the latter torus the original
[corner pressure (1)–(2)](overlap_corner_pressure_dec19.md),
blob **c803fd944a22911d4191ad468db5e5b9b25425d4**, applies since
$\beta/\log(2n)$ stays in a compact positive interval. At
$q=0,1,2$ its logarithmic second moment for the normalized
density is at most $C(2n)^4 s$. The lower bound
$Z_m/Z_{\rm g}\ge e^{-CV}$ there follows from the free count
as in filter (1). The ratio at mass $v=\max(m,\beta^{-1})$
to that at $m$ has log at most $C(2n)^4s$, by monotonicity
and corner pressure (2) if $v>m$. The surface error in
(3) is smaller than every fixed inverse power of $\beta$.
Consequently
$$
 \begin{aligned}
  D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})
    &\le\log\mathbb E_{\rm g}(Z_{\rm g}p_m/Z_m)^2\le C Vs,\\
  \log\mathbb E_{{\rm g},{\rm box}}
       (d\mathbb P_{\rm box}/d\mathbb P_{{\rm g},{\rm box}})^2
    &\le C n^4s,\qquad
  Z_m/Z_{\rm g}\ge e^{-CV},\qquad Z_v/Z_m\le e^{CVs}.                 \tag{5}
 \end{aligned}
$$
For example the logarithm of the second moment is the
combination of log integrals at $q=2,0,1$ with coefficients
$1,1,-2$ and $\theta=0$. For the full-torus bounds alone
choose $c_0=0$, so every $i\ge j$ is covered.

At $N=2n$, [the filter count (2)](overlap_spatial_filter_dec22.md)
as applied to all positive masses in [gauge §1](overlap_thermal_rows_gauge_dec23.md)
gives $\operatorname{Tr}f(M)\le C Vs$ except with probability
at most $e^{-V\beta^{-1-1/440}}$ under $\mathbb P_m$.
With $\theta=\beta^{-2}$, the exponential moment on the
complement costs at most $e^{12V\theta-V\beta^{-1-1/440}}$.
Thus the log moment is at most $C V\theta s$.
Apply (3) at this tilt and zero tilt, both with $q=1$,
using $\beta^3/n=o(\theta s)$. Exponential Markov with
a sufficiently large constant proves on **all** the tori
in (1)
$$
 \boxed{\displaystyle
       \mathbb P_m\{\operatorname{Tr}f(M)>C Vs\}
                             \le e^{-c V\beta^{-2}s}.}               \tag{6}
$$
Also every face has expected deficit at most $C/\beta$.
Indeed on the matched torus this follows from the pure
energy exponential bound. For arbitrary volumes use (3)
at $q=\theta=0$ also with $\beta$ replaced by $3\beta/4$.
The [pure energy moment §2](../joint65_20261211/overlap_physical_tails_dec12.md)
at $\beta/4$ then has log at most $CV$ by the matched
bound. Apply the entropy inequality with (5) to the sum
of deficits times $\beta/4$, and translate each orientation
separately. No interchange with a zero-mass pressure limit
is used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
