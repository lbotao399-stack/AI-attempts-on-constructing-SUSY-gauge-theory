# Wilson source coefficients at prescribed arrays of spatial links

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14 and C18 at B08.5, D02, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the source series and shrinking cubes](wilson_slice_rows_dec23.md)
through **7687fce877efcb0eaa24ac7fddc5221d73b74c72**.
There are two different conclusions, for the original time sums and
for rows kept away from the observed slices.

## 1. Unrestricted time sums

Let $n\ge\max(2,d)$ divide $N$ with $N/n$ a ternary power as in
[grid §2](wilson_thermal_grid_dec20.md), and assume
$$
                 n^4\log(2+\beta)=o(\log N).                       \tag{1}
$$
At the $n$ terminal times spaced by $N/n$ keep all $3n^3$ straight
spatial grid edges of length $N/n$ per time, with one variable per
oriented positive edge. Write $W$ for the array and $dW$ for product
probability Haar. For instance $n=36d$ gives the terminal spatial
resolution $1/36$ when (1) holds. One can also refine it with
$n/d\to\infty$. The spin seam is the original one.

For a product $F(W)$ of Borel functions of norm at most one, one
per terminal time, let $H(F)$ be the integrated series with this
extra insertion. No time assignment is omitted. For every fixed
total radius $R$,
$$
 \sup_F\left\|H(F)-\exp(\xi^T M\zeta)\int F\,dW\right\|_r
   \le C_R\left[(1+n)d/\sqrt{\log N}+N^{-1/4}\right]+o(1).           \tag{2}
$$
Indeed use rows (4) with $q=n$. The empty reading tends to Haar
in uniform density by [grid (6)](wilson_thermal_grid_dec20.md).
Both terms on the right tend to zero by (1). The estimate extends
by the triangle inequality to sums of such products with bounded
absolute coefficient sum. This includes individual matrix coefficients
of arbitrary labels, with an error independent of those labels.

## 2. All arrays at once

Now in the **two input test families** omit the times within
cyclic distance less than
$$
              J_*=\left\lceil N n
                        \sqrt{\log(2+\beta)/\log N}\right\rceil
$$
of any terminal time. Write $M_*$ for (1) of rows with these
tests. This deletes a time length at most
$$
        C (1+d/n)nJ_*/N=o(1)
$$
in a unit physical interval. Indeed the number of relevant
terminal times there is at most $C(1+n/d)$ and each strip
costs at most $2aJ_*$. In particular $2J_*<N/n$ eventually.
One can instead take tests whose original support already
obeys this separation.

Write $H_*(W)$ for the normalized density of this series relative
to $dW$ and $H_\emptyset(W)$ for its vacuum coefficient. With
$\overline H_*=\int H_*(W)\,dW$, for every fixed integer $u\ge0$,
$$
 \boxed{\displaystyle
 \|H_*-\overline H_*\|_{\mathcal A_u,r}
           \le C_R e^{-c n\sqrt{\log N\log(2+\beta)}} .}             \tag{3}
$$
Here each scalar coefficient uses the absolute Fourier norm of
[history §1](wilson_marked_paths_history_dec23.md), blob
**19c0f1352ba56835225917d3e2e53c1d49c8b3e7**, including the
absolute constant coefficient. The exterior weights are applied
only after this Fourier sum. Thus (3) also controls any ordered
derivatives of total order at most $u$ in unit group directions.

In fact fix $p$ ordinary tags and one time assignment. As in
rows §2 its row norm cost is $(C a)^p$. At every terminal
time with at least one nonzero label select one such edge.
Call the number of these times $s'$. At that time all the
other observed edges are disjoint in bonds from this edge.
The selected entry has Haar mean zero. Apply grid (4), reserving
$J_*$ transfer powers on **each** side of every selected time.
There is room for both reservations even between adjacent
selected times, and there are no rows in their interiors.
Equivalently the projection in grid (2) takes the powers on
one side and the other side is estimated with its ordinary
Schatten norm. This gives the extra factor
$$
             (4\delta_{N/n}^{J_*/N})^{s'},
                  \qquad \delta_{N/n}\le N^{-1/2}.
$$
For the other bound use the proof of history (3) at each such time having
an edge with doubled spin $k_e\ge\beta$, with no translation
average. In that step the bound holds for all $3n^3$ edges:
every selected bond belongs to just one of them, and the charge
for a face is assigned to one maximizing bond. The number of
incident faces per bond stays fixed. The logarithmic costs in
history §2, including both dimension factors, thus add with the
same constants for a varying number of edges. The subsequent
summation over labels here replaces the fixed-list summation
in history (1). At other times use the trivial coherent bound.
Hölder over all slices gives the extra factor
$$
          \exp\left[-c(N/n)
             \sum_{\substack{e\ {\rm edges}\\ k_e\ge\beta}} k_e\right].
$$
These are separate estimates of the same integral. Taking their
geometric mean, each edge costs at most
$C_u(2+\beta)^{4+u}$ upon summing its weighted labels and
matrix indices. This follows from the finite sum below
$\beta$ and the geometric tail above. Only $3n^3$ edges per
active time have to be summed. The nonconstant contribution
after the time assignments is at most
$$
 C^p\left[
   \left(1+2\exp\left(C_u n^3\log(2+\beta)
                -\frac{J_*\log N}{4N}\right)\right)^n-1\right].
$$
The positive exponent cost divided by $J_*\log N/N$ is at
most $C_u n^2\sqrt{\log(2+\beta)/\log N}=o(1)$ by (1).
This proves the claimed decay for each ordinary coefficient.
Absolute Fourier inversion gives a continuous version of
the density, since finite matrix polynomials determine the
measure. Sum $C^pR^p/p!$ and multiply by the deterministic
mixed exponential as in rows §3. This proves (3) also for
the full corrected series.

## 3. Uniform division

With the original division by $Z_1$ the vacuum has integral
one. By (3) it has real density at least $1/2$ eventually,
since the density comes from a real signed measure. Thus
$$
 \boxed{\displaystyle
 \sup_W\left\|\frac{H_*(W)}{H_\emptyset(W)}
                    -\exp(\xi^T M\zeta)\right\|_r
 \le C_R\left[\frac{d}{\sqrt{\log N}}+N^{-1/4}
            + n^2\sqrt{\frac{\log(2+\beta)}{\log N}}\right].}       \tag{4}
$$
Here $M$ is the original entry **without** the time deletion.
To see this, first apply rows (4) with no additional slices,
to $\overline H_*$ and $M_*$. The sum of the radii-weighted
differences of the mixed entries is at most $C_R nJ_*/N$ by
the strip count. The exponent norms are bounded by $C R^2$.
Telescope the exponential. For the division use (3) once on
the numerator and once on the denominator. The same argument
bounds the deviation in any fixed number of group derivatives
using the reciprocal product rule, with a constant depending
also on that order.

The right side of (4) vanishes. It is uniform for the
prescribed spatial products even within the open one-loop
mass interval. This calculation leaves the terminal temporal
links integrated. It proves neither unrestricted time sums
at each prescribed array nor division for the full spacetime
blocking map.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
