# A single local magnetic pair and a finite test of its scalar

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap, C16–C17 and XuGap U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input bce718c6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bce718c60d71b846f010c6109ba862bd52e1c756).
[Lean replay](MagneticLocal/README.md).

## 1. Fixing the physical pair

Use A with all four antiperiodic spin seams and P with the twisted
links and periodic spin, the positive exponent and the ordered
half-overlap of [Source §4](overlap_magnetic_source_dec28.md).
Use the stationary hypotheses and the sampled band of
[Registration §§1–2](overlap_magnetic_registration_dec29.md).

Choose the mesh side $m>2$ and sites $i,j$ of
[RegisteredPatch](MagneticRegistration/RegisteredPatch.lean).
For the two periodic functions $f,g$ take the translates at those
sites of [meshCell](MagneticTest/MeshPartition.lean).
They are smooth, supported off the period diagonal as a pair,
and admit lifts in a common box of radius less than $1/4$.
The translates are nonnegative and sum to one, so $0\le f,g\le1$.
[MeshColumn](MagneticLocal/MeshColumn.lean) samples these functions
on the terminal grid and the microscopic grid. The tests in the
terminal slot calculation are exactly the restrictions used by the
finite sign matrix at that grid size.

Write $n,a_0,h,C,x,c$ for the terminal parameters of
[Source (5)–(6)](overlap_magnetic_source_dec28.md).
At fixed $m$, delay $x$ with the original bounds on stencil mass
and path length. For $\delta$ the shift cost, $Z$ the zero-mode
bound, $b$ the leading word bound and $e$ the interaction cost in
Source (3)–(4), [MeshDelay](MagneticLocal/MeshDelay.lean) gives
$$
 \delta\le \frac{m^{-8}}{144},\qquad
 14Z^4 b^2e\le\frac{m^{-8}}8,\qquad
 18\delta+14Z^4 b^2e\le\frac{m^{-8}}4 .                            \tag{1}
$$
Indeed the path term is bounded by a fixed multiple of
$(1+\mathrm{blockRadius}(x))/n$. Apply
[side_late](NativeGrid/LogDelay.lean) at power one with the extra
factor $144m^8$. Use $e\to0$ against the fixed remainder cap.
[StableChoice](MagneticLocal/StableChoice.lean) intersects these
conditions with the original delay. The pair is chosen before $x$,
the period and the depth. The result holds for every admitted
history and sampling width.

At a point in the magnetic patch take one normalized missing pair
$u,v$ with $v$ orthogonal to $u$ and its antiunitary partner.
Use the ordered four columns of [PairedLimit](MagneticSource/PairedLimit.lean).
Let $D_{\rm red}$ denote the corresponding reduced matrix, and
$\mathrm{modeRead}$ the alternating four-creation coefficient for
$f,g$ at this pair. At **every finite truncation** of the exponential,
[MeshError](MagneticLocal/MeshError.lean) and
[MeshReading](MagneticLocal/MeshReading.lean) give
$$
 \begin{aligned}
 \mathrm{wordRead}
   &=\det D_{\rm red}\,(\mathrm{modeRead}+\mathrm{error}),\\
 |\mathrm{error}|&\le m^{-8}/4,\qquad
 \operatorname{Re}(\mathrm{modeRead}+\mathrm{error})>m^{-8}/2,\\
 \det D_{\rm red}&=\operatorname{Re}\det D_{\rm red}
       \ge(c/n)^{6n^4-4}.
 \end{aligned}                                                     \tag{2}
$$
Use [uniform_marked](MagneticSource/SeriesError.lean) with the actual
short stencils for these two cells and (1). The signed stability
bound of Registration §2 applies to this error. The determinant
bound is [ordered_volume](MagneticGrid/OrderedReading.lean) on the
same graph. Multiplying the real part by the stationary exponent
and $(a_0^4 h^{-2})^2$ gives the lower bound
$$
 e^{-C(1+x)n^4} a_0^8 h^{-4}(c/n)^{6n^4-4}\,\frac{m^{-8}}{2}.       \tag{3}
$$

## 2. One patch integral

Let $E$ be the magnetic patch of radius $n^{-4}$, $\mu$ its ambient
product Haar probability and $N$ the microscopic depth.
On the microscopic grid take $g_0$ to be the density of the
original marked integral with $f,g$, times $e^{-u_0^P}$.
Use the same factor on the vacuum. Both densities are nonnegative.
Their pointwise product is zero by [mesh_exclusion](MagneticLocal/MeshColumn.lean).
In particular no pointwise division by the vacuum occurs.

For the normalized kernels $w_i$ of
[Registration (1)](overlap_magnetic_registration_dec29.md)
propagate the two columns by the same chain. For the marked column,
$$
 g_{i+1}(V)=\int g_i(U)w_i(U,V)\,dU,\qquad
 p_N=\mathbf1_E,\qquad p_i(U)=\int w_i(U,V)p_{i+1}(V)\,dV .
$$
[ExactBonds](MagneticLocal/ExactBonds.lean) constructs the densities
at every side, including the two endpoint identifications. Each
signed discrepancy in Registration (1) vanishes. Thus
$$
 \int_E g_N\,d\mu=\int p_0 g_0
 \le e^{-u_0^P}\mathcal Z_P(f,g).                                   \tag{4}
$$

The interacting source input in
[meshMatch](MagneticLocal/MeshMatch.lean) is the following equality.
For integrable readings $F_l$ on $E$, eventually given almost
everywhere by the finite words of §1 with the stated costs, require
$$
 \lim_{l\to\infty}\int_E F_l\,d\mu=\int_E g_N\,d\mu .                \tag{5}
$$
The index $l$ labels approximants. The truncation order, sampling
width and ordered frame may depend on the draw. No passage under
the integral is required. Inequality (3) applies before taking this
limit. Exact propagation proves (4) and leaves (5) as an input.

For the vacuum use [VacuumTags](MagneticTest/HeldUpper.lean) on
this same chain. The absolute tagged cost at the terminal sites
gives $e^{-u_0^P}\mathcal Z_P\le S.\mathrm{upper}$ with the fixed
data $S$ of [MagneticScales](../mass_gap_formal_20261227/XuGap/MagneticScales.lean).
For all sufficiently deep cutoffs the vacuum is strictly positive by
[fixed_time and raw_sector_margins](MagneticSector/WideThreshold.lean).
By [haar_volume](MagneticGrid/HaarVolume.lean),
$\mu(E)\ge(c n^{-12})^{4n^4}$. Equations (3)–(5) and
[MeshQuotient](MagneticLocal/MeshQuotient.lean) imply
$$
 \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}\ge
 \frac{(c n^{-12})^{4n^4} e^{-C(1+x)n^4}a_0^8h^{-4}
                  (c/n)^{6n^4-4}}{2 S.\mathrm{upper}}\,m^{-8}.      \tag{6}
$$

The P period is $n a_0$. The two physical integrals of the test
functions each equal $(n a_0)^4m^{-4}$ by
[mesh_mass](MagneticTest/MeshPartition.lean).
Dividing (6) by their product cancels the mesh exactly.
[MeshMass](MagneticLocal/MeshMass.lean) gives
$$
 0<\mathrm{meshFloor}(S)=
 \frac{(c n^{-12})^{4n^4}e^{-C(1+x)n^4}a_0^8 h^{-4}
                    (c/n)^{6n^4-4}}{2 S.\mathrm{upper}\,(n a_0)^8}
 \le
 \frac{\mathcal Z_P(f,g)}{\mathcal Z_P (n a_0)^8 m^{-8}} .          \tag{7}
$$
The choice of $S$ can depend on $m$. This bound is uniform in the
subsequent cutoff and larger A period with this fixed $S$.

## 3. Recovering the scalar with finitely many rotations

Use the notation of
[NeutralOrbit](../mass_gap_formal_20261227/XuGap/NeutralOrbit.lean)
and [PeriodicComparison](../mass_gap_formal_20261227/XuGap/PeriodicComparison.lean).
Here $E$ is now the finite-dimensional complex space of centered
fields, $F$ the space of dotted variations and $q:E\to F$ the
variation. Write $R.\mathrm{act}(g)$ for each rotation and discrete
charge action. On invariant closed elements assume the stated
exactness through $R.b$. The functional $m$ here is the periodic
linear reading on $E$. Closed shells imply $m\circ R.b=0$ by
[periodic_variation](../mass_gap_formal_20261227/XuGap/PeriodicShell.lean).

On $E\times\mathbb C$ take two families of linear tests, for
$Q.\mathrm{eval}(j)$ separating $F$,
$$
 z-m(R.\mathrm{act}(g)x),\qquad
 Q.\mathrm{eval}(j)\big(q(R.\mathrm{act}(g)x)\big) .                 \tag{8}
$$
On their common kernel, $q(R.\mathrm{act}(g)x)=0$ and
$m(R.\mathrm{act}(g)x)=z$ for all $g$. The normalized invariant
average of this **one** $x$ is invariant, closed and has reading
$z$. Exactness and the closed shells force $z=0$.
Thus the projection onto the last coordinate belongs to the
linear span of (8), by annihilating their common kernel.
Choose a basis from the generating family. Its length is at most
$\dim_{\mathbb C} E+1$. For the selected tests and their complex
coordinates, [FiniteOrbit](MagneticLocal/FiniteOrbit.lean) and
[OrbitWeights](MagneticLocal/OrbitWeights.lean) give
$$
 \begin{aligned}
 z&=\sum_{\substack{k\\\mathrm{selected\ tests}}}
       \mathrm{coeff}(k)\,\mathrm{orbitTest}_k(x,z),\\
 1&=\sum_{\substack{k\\\mathrm{selected\ scalar\ tests}}}
       \mathrm{coeff}(k),\\
 |z|&\le\sum_{\substack{k\\\mathrm{selected\ tests}}}
       |\mathrm{coeff}(k)|\,|\mathrm{orbitTest}_k(x,z)|.
 \end{aligned}                                                     \tag{9}
$$
The second equality evaluates the first at $(0,1)$. The weights
need no sign condition.

Let $r$ denote the moving probe parameter, $t$ the ordered lattice
indices and $\xi$ the four-space scalar. Take $x=d(r)$, the common
contact coefficient in PeriodicComparison, and $z$ equal to the
normalized microscopic reading on the right of (7) minus $\xi$.
Use the following finite inputs of [OrbitRows](MagneticLocal/OrbitRows.lean).

* For a selected scalar test take the two common expansions with
  coefficients $u_g(r)$ and $R.\mathrm{act}(g)d(r)$ on the same
  separated probes. The finite rows supplied by
  [MovingProbes.stable](../mass_gap_formal_20261227/XuGap/MovingProbes.lean)
  bound the norm of their difference by a fixed constant times
  the norm of the differences of the readings. Thus
  $u_g(r)-R.\mathrm{act}(g)d(r)\to0$.
  Require the periodic remainder $z-m(u_g(r))\to0$ with $t$
  taken first for each $r$. This gives the first test in (8).
* For a selected dotted test take only the rotated expansion on
  the moved spectator rows. Its measured chiral values tend to
  zero. The Ward identity on a fixed basis is eventually simultaneous
  on $E$ and therefore acts on $R.\mathrm{act}(g)d(r)$ itself.
  The finite stable rows for $F$ give
  $q(R.\mathrm{act}(g)d(r))\to0$. This gives the second test in (8).

By (9) the scalar difference tends to zero in the iterated filter.
It depends only on $t$. For each neighborhood of zero there is
therefore a probe parameter at which its preimage is eventual in
$t$. This proves convergence in $t$ alone by
[OrbitLimit](MagneticLocal/OrbitLimit.lean). No bound on $d(r)$
or prior limit of the P reading is used.

## 4. Cutoff, period and sector

Use the same bare coupling, spacing, wave factors and compensation
density in the two geometries as in
[SharedBoxes](MagneticTest/SharedBoxes.lean). The filter on $t$
takes the cutoff first at each fixed A period, then the A period
to infinity. For the lower bound (7) it suffices that the registered
expansions hold frequently in this filter. In detail, for arbitrarily
large selected periods they must hold at arbitrarily deep selected
cutoffs. Intersect this event with the eventual microscopic vacuum
threshold. The reading there is real. Its convergence from §3 and
[MeshScalar](MagneticLocal/MeshScalar.lean) give
$$
 \operatorname{Im}\xi=0,\qquad
 0<\mathrm{meshFloor}(S)\le\operatorname{Re}\xi .
$$
[MeshOrder](MagneticLocal/MeshOrder.lean) restores the two original
integrals of the smearing functions in the limit of the unscaled
reading.

Finally impose the packet, scalar, compact field, angular expansion,
stress, current, spin, locality and cyclicity hypotheses of
[gap_of_mesh_fields](MagneticLocal/LocalGap.lean) in one sector.
For its scalar vacuum value $v$, the indicated
[vacuum square](OperatorTransfer/VacuumSquare.lean) gives
$$
 v^2=\xi,\quad
 2\operatorname{Re}v\operatorname{Im}v=0,\quad
 (\operatorname{Re}v)^2-(\operatorname{Im}v)^2
 \ge\mathrm{meshFloor}(S)>0 .
$$
Thus $\operatorname{Im}v=0$ and $2v\ne0$.
[gap_of_compact_fields](OperatorTransfer/PhysicalGap.lean)
then gives one $d>0$ for the complete spectral projector of the
sector and the support of its physical joint measure,
$$
 P(d)w=\langle\Omega,w\rangle\Omega,\qquad
 p\ne0\ \Longrightarrow\ p^0\ge0,\quad
 d^2\le (p^0)^2-\|\mathbf p\|^2 .
$$
Here $\Omega$ is the normalized vacuum and $w$ any sector vector.
The scalar floor in (7) does not give a numerical value for $d$.

The recurrent interacting history, the word and vacuum tag estimates,
(5), the finite physical Ward and common expansion inputs in §3 and
the realization of those continuum hypotheses on the same lattice
limit remain open. This conditional theorem does not supply
[XuGap.ActualLatticeMassGapStatement](../mass_gap_formal_20261227/COMPLETION.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
