# Two separated periodic mass sources with a uniform compression bound

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Here we use the periodic auxiliary
box $T$ and the same original all-AP measurements as
[Moving pair](moving-pair.md). Keep the unnormalized
compensated scalar common to both preparations as there.
This estimate supplies a choice of the two mass profiles
directly at lattice level. It requires neither weak unique
continuation of continuum zero modes nor convergence of a
specified frame of them. We still need the rank and positive
singular value bound and the terminal marked comparisons.

## 1. Compress a striped test to any four missing columns

Take a smooth nonnegative function $w$ of period one, integral
one, supported in the interval of radius $1/8$ about zero
modulo one. For a fixed positive integer $m$, in unit torus
coordinates $y$ use
\[
              f(y)=w(m y_1),\qquad
              g(y)=w(m y_1-1/2).                                   \tag{1}
\]
They have integral one and distance at least $1/(4m)$ between
supports. Keep $m$ fixed when taking limits. On the torus of
side $d$ the corresponding physical profiles are $d^{-4}f(x/d)$
and $d^{-4}g(x/d)$.

Use a paired isometry $E_n$ onto the four-dimensional missing
space of [Band (5)](../mass_gap_20261227/gap_twisted_band_dec27.md).
Write $H_f=E_n^* f(\cdot/n) E_n$ and similarly for $g$.
Suppose on its unit sphere
\[
       \Big(\sum_o |U_{o,1}u(o+e_1)-u(o)|^2\Big)^{1/2}\le C/n       \tag{2}
\]
in the actual unitary transports. This follows from Band (4)
on the zero space and the smooth local frame cost $C/n$ by
a finite chart cover. Take cutoffs one on larger neighborhoods
of the chosen subcharts so the one-link differences are inside.
In particular the constant can be fixed before the terminal
ratios when that estimate is uniform. It also follows directly
by the free symbol lower bound and the $\ell^2$ version of
the first-moment comparison in
[Local band count §1](local-band-count.md).

For $\mathcal W=\sum_{j\ne0}|w_j|/|j|$ with $w_j$ the Fourier
coefficients, we have
\[
  \max(\|H_f-1\|,\|H_g-1\|)
        \le \frac{C\mathcal W}{2m}+
               \sum_{|j|> n/(2m)}|w_j| .                           \tag{3}
\]
Indeed for a unit column combination let $b(o)=|u(o)|^2$.
It is periodic and sums to one. Its first difference has
$\ell^1$ norm at most $2C/n$ by Cauchy–Schwarz, even across
a seam. Summation by parts gives
\[
   \left|\sum_o e^{2\pi\mathrm i j m o_1/n} b(o)\right|
       \le\frac{2C/n}{|1-e^{2\pi\mathrm i j m/n}|}
       \le \frac{C}{2 |j|m},\qquad 1\le |j|m\le n/2 .
\]
Bound the rest by one, including any aliased constant modes.
For $g$ only a factor $(-1)^j$ changes. This proves (3)
as an operator norm bound by testing all unit combinations.

Choose $m$ with $C\mathcal W/(2m)\le1/8$, then $n$ large
enough for the tail to be at most $1/8$. For an elementary
choice using no Fourier coefficients use
$|w_j|\le\|w''\|_1/(4\pi^2 j^2)$ by parts. Now both
compressions are at least $3/4$ and, with
$\tau=\operatorname{Tr}_{\mathbb C}/2$,
\[
             (\tau H_f)(\tau H_g)-\tau(H_fH_g)\ge9/8 .             \tag{4}
\]
Indeed $(\tau H_f)1-H_f$ interchanges the two paired
eigenvalues of $H_f$ and one takes its trace against $H_g$.
The bound is uniform in the links on the patch and in all
incoming data satisfying (2). It needs no commutation of
the two compressions.

## 2. A terminal estimate without a continuum determinant sample

Use [Terminal four §§1,2,4](terminal-four.md) with the
following inputs in place of its continuum frame estimates.

* Use [Local band count](local-band-count.md) for the terminal
  $F$, the kernel and positive complement of Band (5), and
  the bound $\|F-H\|_{\mathrm{abs}}\le C_L n^{-2}$ of Band
  (1) for the original comparison projection $H$. Here
  $\mathrm{abs}$ uses both absolute row and column sums.
  The constants of the free symbol and chart comparison
  used for (2) and the site bound can be chosen before the
  ratios, allowing $n$ sufficiently large after them.
* Use the same complete normalized marked arrays with the
  per-root, cover, weak chart, scalar and comparison estimates
  of Terminal four on these profiles. The separated pair
  uses their actual distance, so the exponential in
  [Pair (6)](../mass_gap_20261227/gap_twisted_pair_dec27.md)
  may depend on $m$. The two profiles have bounded smooth
  norms after fixing $m$. They are constant in three directions
  and require no localization to one chart of the gauge bundle.
  On each short lifted support one uses the corresponding
  smooth scalar profile.
* Keep the sign of the **original** microscopic mass pair
  and the nonnegative terminal marginal on the ordinary
  preparation. These follow as in Pair (3) when the two
  actual bare marks are the common real pure mass and
  the auxiliary law is positive with empty reading one.
  The spin sign is periodic on $T$ and the color transport
  is real. No sign is assumed for a paired comparison mark.

After stripping the common scalar, $A(U)$ once and
$a_0^8 h^{-4}$, the terminal answer with the unit-side
profiles differs from the left side of (4) by at most
\[
             C_0 e^{-m_0}+C_L' h^{-2}+o(1) .                        \tag{5}
\]
Here $m_0$ is the cover cutoff of Terminal four, unrelated
to $m$. The constant $C_0$ precedes the ratios, $C_L'$
precedes $h$, and the final error tends to zero for large
$x$ after these choices.

To prove this, for exactly four slots use $V_n=(1-H)E_n$.
Since $F E_n=0$, the maximum site difference from $E_n$
is at most $C_L n^{-4}$ by the absolute row bound and
Local band count (2). Thus the maximum of $|V_n(o)|$
is bounded by $C n^{-2}$ with $C$ fixed before the ratios.
The determinant of four such slots costs $C n^{-8}$.
This pays all $n^8$ choices of the roots. One can now
discard the long four-slot terms using just the spare
cover exponent, with the first error in (5). On short
terms replace $V_n$ by $E_n$, at cost $O_L(n^{-2})$
after summation. Move each evaluation to its root in the
local frame by Local band count (3). For lengths bounded by
$C_L(1+\log n)^{C_L}$ the cost per changed evaluation is
$n^{-2}o(1)$, so the summed change is $o(1)$. Finally use
the weak radial derivative bound and the exact constant
reading of the column as in Terminal four §3. The result
is precisely (4) with **lattice** $H_f,H_g$, by exterior
polarization in the missing frame. No limiting Riemann sum
for $E_n$ is taken.

For more slots use (4) of Local band count at exponent two,
then Band (8)–(10) and Terminal four §2. They give the
second error in (5). All scalar and mixed errors of Terminal
four §4 use the same upper bound from four necessary creations,
so give the last error. The field calibration must be the
one used for the AP mass. Costs must be compared after
compensating at the same scalar per site. No lower estimate
in another scalar convention is implicit.

Choose the successive errors to total at most $5/8$. This
gives at least $1/2$ on every patch link configuration in
the stripped units. With the terminal scalar bound
$\exp[-C(1+x)n^4]$ and the patch radius $c_0 n^{-2}$ of
Local band count one obtains for the **physical unit-integral**
profile pair
\[
  S_N\ \ge\
     \frac{a_0^8}{2d^8 h^4}\,
          (c n^{-6})^{4n^4}\exp[-C'(1+x)n^4]=:s_* >0 .            \tag{6}
\]
Here $S_N$ is the ordinary undivided reading of Moving pair,
and all coefficients on the right are independent of the
fine depth and selecting AP period. The determinant bound
(5) of Local band count is included in $C'$. Each independent
$SU(2)$ link ball has Haar mass at least $c n^{-6}$ by the
three-dimensional chart. The enlargement of the link patch
is allowed for the weak chart estimates using only plaquette
chords $O(n^{-2})$, and for the bounds checked on that
larger set. If a marked estimate is supplied only on the
original radius $n^{-4}$, (6) holds with $n^{-12}$ in place
of $n^{-6}$. No cancellation with an exterior signed
integrand is used.

## 3. Transport to the chiral square

Use the change-of-start and compensation hypotheses of
Moving pair, and the AP local tests of
[Periodic testing §§1–2](periodic-testing.md) at side $d$
on the same bare data. We spell out the extension needed for
(1), as the supports need not lie in a single reflection
cell. Require those same AP bounds and identities for the
finite small patches below at each fixed resolution.

Split the profiles by smooth nonnegative partitions into
small balls of diameter below $d/100$, also much smaller
than their separation. A pair of pieces lies in two disjoint
balls. The proof of Moving pair applies to each such pair
using its actual distance. Sum the finite errors. For
the paired Ward test one can compare each normalized
nonzero pair to the two unit bumps in the reference chart.
The three differences of
[Magnetic comparison (1)](magnetic-comparison.md)
work on the torus for such balls. In each difference the
fixed support lies in **one** small ball. Its complement
is connected. Choose a third small ball off the four
given balls and use finite paths and partitions in the
successive complements. In a coordinate box a zero-integral
test is a divergence by integrating in the first coordinate
after subtracting its marginal times a unit bump, then
repeating on the remaining coordinates. Along a path move
the excess integrals by unit bumps on successive overlaps.
Thus all needed derivative tests can be kept in small balls
away from the unchanged support. This step would fail if
one simply assumed that the complement of the entire
striped support was connected.

In transferring the empty divergence on the complement
of the two flux cutoffs one now has **three** small patches,
the two spectators and one piece of the empty divergence.
In each coordinate modulo $d/2$ the three projected
intervals have total length less than $3d/50$ after
slight enlargement. A free interval has length at least
$(d/2-3d/50)/3>d/8$, sufficient for a fixed grid cut
at spacing at most $d/32$ with positive margins.
With the same cut convention for each given reading as
in Periodic testing, its reflection argument applies. The
two incident shell tests use just two patches. Use periodic
spin on $T$ to pass to the complement and the actual AP
local equations to remove each tested difference. The
pairing on $T$ is consequently its reference value times
the product of the two integrals. Their finite sum has
coefficient one. Taking the ordered limits in Moving pair
and Periodic testing thus gives
\[
                  s_*\le b\,\xi,\qquad |b|\le B,\qquad
                          \xi\ge s_*/B .                             \tag{7}
\]
The last inequality uses the physical nonnegative sign of
$\xi$ and $B>0$. It is conditional on the joint estimates
above, including the filled AP word estimate for the
subtracted shell. The small auxiliary period and the
strip frequency stay fixed. No estimate here gives a
lower bound uniform as the reference coupling is removed.

## 4. Checks

[Finite tests](test_np_strip.py) check aliasing in (3),
the paired polarization without simultaneous diagonalization
and the determinant counting integral. They use deterministic
model data. They do not verify the AP estimates or compute
a physical value for the right side of (7).
