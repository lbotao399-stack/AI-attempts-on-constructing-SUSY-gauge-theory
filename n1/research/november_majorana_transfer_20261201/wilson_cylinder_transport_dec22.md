# Wilson paths with a periodic long direction at every critical candidate

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08.5, D02, B09 and D10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **4bb467e6556d77bee45a4892f8b6db79bfe1d170**.

## 1. Two transfer directions and three short periods

Use the original Wilson cylinder of [parity (1)–(5)](wilson_cylinder_parity_dec22.md)
with short periods $N$ in physical time and in two spatial axes
$y,z$, long periodic spatial direction $x$ of length $L_1\ge N$,
$m\in J\Subset(-1,\infty)$, $\beta=4/g^2$ with $\beta/\log N$
in a compact positive interval. The original negative exponent,
charge divisor, temporal antiperiodicity and all temporal Haar
integrals are kept. Let $Z_1$ be the physical vacuum and $Z_2$
its partner with $x$ also antiperiodic. For each sufficiently
large $N$, choose $L_*(N)\ge N$ so that
$$
                  Z_2/Z_1\le 2\qquad(L_1\ge L_*(N)).                 \tag{1}
$$
Such a threshold exists uniformly on the displayed compact parameter
sets by parity (5), applied with fixed $N$ first. We will use (1)
just once on the full word.

Write $h=1/\beta$. For transfer in either time or $x$ let $M$ be
the length of the transfer circle and $D$ the length of the other
one. In the positive transfer trace take antiperiodic spin along
the transfer axis. In its spatial slice use either sign in the
direction of length $D$, keeping the other two periodic. For a
list $l$ of doubled spins on this slice with
$|l|=\sum_{v\ {\rm sites}}l_v$, the original Gauss-singlet
multiplicity trace satisfies
$$
                 Z_l^{\rm stat}\le Z_2 e^{-4cMh|l|} .                \tag{2}
$$
Here $M,D\ge N$, one equal to $N$, and there is no restriction
on the larger period. This is an estimate per list. The global
count of lists on a slice of volume $D N^2$ is not bounded by
the corresponding count for a cube.

## 2. Uniformity of the local comparison in the two lengths

We give the details needed to use
[the local improvement (1)](wilson_holonomy_spin_dec20.md) and
[reflection §§2–4](wilson_holonomy_reflection_dec20.md) for (2).
At the input main, the improvement gives a fixed radius and
a gain $\gamma M h$ in log trace for a list with maximum at
most eleven and either a label larger than one or a unit label
with an occupied neighbor. We verify the same statement here.

* Use $M$th roots of traces throughout. The tile estimate on
  each rectangle is [passage §1](wilson_cylinder_passage_dec22.md)
  **before** using its (1),(2), hence relative to the input
  sector itself. The estimate is uniform at bounded site cap,
  with no restriction on the total number of sites carrying
  slots. The spatial sign calculation of local improvement §2
  is unchanged. [Static sectors (3)–(7)](wilson_static_sectors_dec20.md)
  uses $M$ in thermal Hölder, the six incident bonds and the
  same one-bond convolution. No total spatial size enters these
  inequalities.
* [Static threshold (1)–(4)](wilson_static_threshold_dec19.md)
  uses $M/\log\beta\to\infty$ to discard its upper entry tail.
  In [the spectrum](wilson_static_spectrum_dec19.md) and
  [the limiting test §§1–5](wilson_static_limit_dec19.md)
  the paths, detachment cubes and finite powers of the spatial
  curl can be fixed before sending the shortest length to infinity.
  The shell estimate compares the same exterior block and uses
  the $M$th root. All cubes of any fixed tested size have identical
  incidence once $N$ is large. Thus the contradiction for a fixed
  nonzero log gain or loss per adjoint applies to any bad sequence
  of rectangles. The resulting common change bound $\epsilon_N$
  tends to zero, taking a supremum over the two lengths as well
  as the original capped lists, sites and spin choices.
* [Replacement §§2–4](wilson_cube_replacement_dec20.md) charges
  only the number of changed bonds. In particular its (3),(6)
  use $M$ in place of the trace power and the same $\epsilon_N$.
  In [flatness (1)–(4)](wilson_cube_flatness_dec20.md) stop the
  growing spatial cubes at the first side above $N/8$.
  They still fit, and
  $\delta=h(1+\log\beta)+\epsilon_N^2$ satisfies $N\delta\ge1$
  eventually. The tree paths of
  [the frame estimate](wilson_cube_paths_dec20.md) stay in those
  cubes. These statements use no count of possible centers.
* For [occupation §§1–3](wilson_cube_occupation_dec20.md)
  use $R=\lfloor\delta^{-1/48}\rfloor$ and the free grid in
  lengths $n_i=D,N,N$ with real sign angles $\theta_i=0,\pi$.
  Its normalized low-energy count at threshold $a\le1$ is at most
  $C_J\prod_{i\ {\rm axes}}(a+1/n_i)\le C_J(a+1/N)^3$.
  Indeed the centered momenta must have $|k|\le C_J a$.
  For the smooth part of its symbol use the Fourier coefficients
  $\widehat f$ on $\mathbb Z^3$. At a spatial displacement $u$
  the aliasing formula is
  $$
    \frac{1}{DN^2}\sum_{k\ {\rm grid}} f(k)e^{-\mathrm i k\cdot u}
    =\sum_{a'\in\mathbb Z^3\ {\rm images}}
        e^{\mathrm i a'\cdot\theta}
        \widehat f\big(u+(n_i a'_i)_i\big).
  $$
  At $|u|>R$ in centered coordinates the sum of absolute errors
  over the displacement tail costs at most the original infinite
  Fourier tail, since the lifts are distinct. At $a=R^{-2/3}$
  the squared low row costs $C R^{-2}$ and the high tail costs
  $C R^{3-36}a^{-38}$. The thermal factors $R^3/M$ and $e^{-cMa}$
  are no larger than their values for $M=N$. The compact small
  boxes used in [local charge (2)](wilson_cube_charge_dec20.md)
  therefore give the same vanishing Fock term against fixed local
  coefficients.
* In [local maxima (2)–(4)](wilson_static_maxima_dec20.md)
  the thermal tail uses $e^{-M h^2}$, absorbing every fixed
  power of $\beta$. The finite-band expansions, electric
  reality and [current (2)–(6)](wilson_static_current_dec20.md)
  concern fixed supports. The limiting lattice in
  [flow (1)](wilson_static_flow_dec20.md) and
  [separation (1)](wilson_static_separation_dec20.md)
  is still $\mathbb Z^3$. Thermal Hölder errors of order $1/M$
  are $o(h)$. Consequently failure of the stated local gain,
  with counterexample balls increasing arbitrarily slowly below
  $N/4$ and gains tending to zero in units of $Mh$, would give
  the same forbidden locally maximal list at the counted site.
  This is the selection of [exclusion §2](wilson_static_exclusion_dec20.md),
  before any sum over centers.

For the reflection step take antiperiodic spin first on the second
axis, of length $D$. Use the maximum of reflection (4), with $M$
in the exponential weights. It exists at each finite rectangle
by the same large-label potential. The gain just proved and the
single-bond estimate exclude large labels and all but isolated
fundamentals. Reflect in a gap of the circle of length $D$.
In the notation of reflection §3 the two counts are now related by
$$
        \delta_0 Mh(n_j+n_{j+1})\le f(\log 2+\delta_0 Mh),
$$
where $\delta_0>0$ is its fixed small weight and $f$ counts sites
on the opposite fixed slice, zero for $D$ even. Summing over the
$D$ gaps counts each occupied site twice on the left and at most
once on the right. Since $Mh\to\infty$, the maximum is empty.
For an input periodic along the second axis use reflection (2)
on a gap with opposite fixed total doubled label at most $|l|/D$.
This loses at most $|l|/D$ in log dimension and retains at least
$2(1-1/D)|l|$ in combined reflected labels. This proves (2) after
decreasing $c$, uniformly in the aspect ratio.

## 3. Disjoint paths

Use the ordered insertion $\mathcal O$ of
[physical transport §§1–2](wilson_holonomy_paths_dec21.md)
with $p$ deterministic unit site rows and no additional scalars.
Assume the paths are bond disjoint, coordinate monotone on lifts
of span less than each period and have a straight piece of length
at least one fourteenth their total length. Each matrix entry
in doubled spin $k_j\ge1$ is between unit vectors. Write
$\Lambda=\sum_{j\ {\rm paths}} k_j L_j$ for total weighted length
and $\Lambda_t,\Lambda_x$ for its parts along time and $x$.
For $L_1\ge L_*(N)$,
$$
 \boxed{\displaystyle
 \frac{|I^{\rm phys}[\mathcal O]|}{Z_1}
   \le 2 C_J^p \prod_{j\ {\rm paths}}(1+k_j)\,e^{-c' h\Lambda}.}       \tag{3}
$$
There is just one factor two, independently of the number of paths.

First work in units of $Z_2$. Transfer once in time and once in
$x$. In the latter choice insert parity on the original periodic
$x$ seam and retain the physical time sign as a transverse sign.
Read each path forwards in the corresponding axis, reversing and
dualizing when needed. Contract the unsplit middle slots as in
physical transport §1. Using (2) for each cut, including the
empty case, the respective bounds are
$C_J^p e^{-4ch\Lambda_t}$ and $C_J^p e^{-4ch\Lambda_x}$.
The Schatten exponents on each half are $2N$ and $2L_1$ respectively.

For paths with a chosen long piece in $y$ or $z$ let $\Lambda'$
be the sum of the weighted lengths of these pieces. In physical
time use [the two continued halves (2)–(4)](wilson_holonomy_halves_dec20.md)
with **only** the axis $x$ for the perpendicular transfer. Every
selected piece is perpendicular to $x$. The deformed trace has
$N$ physical transitions and the kinetic modulus cost there is
$2e^2\beta N$ times the sum of squared displacements. Its continued
scalars and all the temporal characters lie on single $x$ slices.
Thus the trace bound there uses $L_1$ transfer powers with
Schatten exponent $L_1$, and returns $d_l Z_2$ times the same
modulus cost before the $2N$th root. The joint middle slice
estimate uses only the bounded spatial Wilson matrix and bounded
face incidence. With the coherent resolution and displacement
$\kappa h$ of physical transport §2 for small fixed $\kappa>0$,
the resulting third estimate in $Z_2$ units is
$$
    C_J^p \prod_{j\ {\rm paths}}(1+k_j)
                    \exp(\Lambda_t/N-\kappa h\Lambda'/2).
$$
Here $\log d_l\le |l|$ on the affected halves and the two halves
on each temporal cut share its list. Take the geometric mean of
the three bounds. Since $1/N=o(h)$ and
$\Lambda\le14(\Lambda_t+\Lambda_x+\Lambda')$, this gives (3)
by (1). In particular no further spin cost is incurred on the two
short spatial directions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
