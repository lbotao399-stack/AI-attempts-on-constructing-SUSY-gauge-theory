# Selecting the physical cut with two real readings

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · U1.U10, U1.U18 and U1.U19 · adjoint overlap

## Result and scope

[`conditional_of_ratios`](SectorGap/Application.lean) keeps
the original cut, both cofinal maps, the corrected ordered programme
and every clause of `Outcome`. Only its initial family input differs
from `CorrectedClaim`. The sign test is on two **unsubtracted**
ratios. It asks for neither a current calibration nor a norm bound
on the energy. It uses the selection theorem of Shaoyang Guo
(@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra, in
[#2368](../overlap_energy_selection_20261231/README.md) at
`d82facbfa5eec80d161e8c663fdbabb0d06d2254`.
[BufferSelect](SectorGap/BufferSelect.lean) supplies its seven
premises from the estimates below. It gives no proof of the energy
growth estimate omitted by that theorem.

## One running coupling, two intervals

Use [BareRunning](SectorGap/BareRunning.lean) and [OnGrid](SectorGap/OnGrid.lean),
with the lattice conventions of [LatticeModel](../lattice_gap_dag_20261229/LatticeDag/Checks/LatticeModel.lean).
For fixed $j\ge0$ and indices $i,N\ge0$ set

$$
a_N=\frac{1}{32\,3^{j+N}},\quad L_i=3^i,\quad V_i=L_i^4,\quad
n_{iN}=32\,3^{j+i+N},\quad t_N=\log(1/a_N).
$$

Mass is zero. Set $\alpha=3/\pi^2$, $d=\alpha\log(3)/2$ and

$$
\beta_N(x)=\alpha t_N+B\log(1+t_N)+r_N+x,\qquad
C=(\alpha+B)\log3+E .
$$

Here $B\ge0$, $0\le r_N\le E$ and $r_N-r_{N+1}\le d$. The real
trajectory uses $\max(x,0)$ outside the positive half-line. The
analytic continuation uses $z$. These hypotheses imply the running
limit $\beta_N(x)/t_N\to\alpha$ and
$d\le D_N=\beta_{N+1}(0)-\beta_N(0)\le C$. They permit the
example $B=1/\pi^2$, $r_N=0$. No parameter here is claimed to be
the interacting counterterm determined by the theory.

The programme uses the cut $[C,2C]$ of $[0,2C]$, with radius
$16C$. For the seven-estimate selection **additional analytic data
are required**. Replace the bound $E$ by $E+C$, leaving $r_N$,
$\beta_N$, $a_N$ and $L_i$ unchanged. The auxiliary family then
has range $[0,4C]$, working radius $32C$ and continuation radius
$64C$. The allowed displacement remains $C$. The inner interval
of #2368 is $[C,3C]$ and contains the original cut.
[BufferShift](SectorGap/BufferShift.lean) proves these assertions.

## The five remaining family tests

Write $Y_{iN}=|B_{iN}|$ for the [ordinary zero product](zero-lists.md)
and $r_{iN}$ for the actual mass-zero magnetic to ordinary ratio.
Here $B_{iN}$ refers to the Blaschke product, not the coefficient
of the log correction.

1. `Count` bounds the number of listed zeros by $K_0 V_i$.
2. `Relative` bounds the compensated magnetic integral in the
   disk by $e^{M V_i}$, in the division-free form in [ZeroCosts](SectorGap/ZeroCosts.lean).
3. `Small 1` asks that $Y_{0N}(x)r_{0N}(x)$ be eventually
   bounded below by a positive number at each fixed $x\in[0,4C]$.
4. `StripTwist` asks for
   $\limsup_N Y_{iN}(x)(r_{iN}(x)-1)\le0$. Check all $x$ at
   $i=0$ and only $0\le x\le2C$ at $i>0$.
5. `Endpoints` is the following countable collection of windows
   with real cutoffs on the readings. For every $K,\varepsilon>0$
   and every sufficiently large period index $i$, for each
   $\gamma>0$ and fixed rational $0<a<b<2C$, at every sufficiently
   large $N$ take **one** pair of rationals $a<u<v<b$. Whenever
   $Y_{iN}(u)\ge e^{-V_iK}$ and $r_{iN}(u)\ge\gamma$, require

$$
g_{iN}(v)-g_{iN}(u)\le \varepsilon(v-u),\qquad
g_{iN}(x)=\frac{3}{4\pi^2V_i}\log r_{iN}(x).
$$

The pair may depend on $N$ and may approach the diagonal arbitrarily
fast. The cutoff may depend on the interval and $\gamma$. The period
threshold may depend only on $K,\varepsilon$. The scalar log in Lean
is total. Only a positive interval is used to differentiate it.

## Proof of the sign equivalence

[RatioWindows](SectorGap/RatioWindows.lean) finds a point in the window
where the same two thresholds imply $-e_{iN}\le\varepsilon$.
If either threshold fails anywhere between $u$ and $v$, take that
point. Otherwise $r_{iN}>0$ on the chord. The [exact derivative](SectorGap/RatioSlope.lean)
uses `ChargeCalibration.ratio_derivative` on the original integrals
and $\partial_x\beta_N=1$. Thus $g'_{iN}=-e_{iN}$ and the real
mean value theorem applies.

Fix a limiting triple $(H,r,e)$ attained at $0<x\le2C$ along a
strict cutoff subsequence, with $r>0$ and $Y\to e^{-V_iH}$. Use
a larger deficit cap and $\gamma=r/2$. Take rational windows
shrinking to $x$ from below. [WindowDiagonal](SectorGap/WindowDiagonal.lean)
chooses later indices in that same subsequence. Locally uniform
compactness of the two compensated analytic functions and their
derivatives identifies all three moving readings with the fixed
limits. Both thresholds hold eventually by the strict margins.
This gives the strip sign, including at $2C$.

Conversely, [WindowUniform](SectorGap/WindowUniform.lean) shows that
a failure of the finite pointwise bound on a fixed compact subinterval
with the two thresholds produces a limiting triple there. Both
partition readings stay positive. Its deficit is at most $K$ and its
negative energy at least $\varepsilon$, contradicting the limiting
bound with tolerance $\varepsilon/2$. Fix a rational left endpoint
inside the open window. If it passes the thresholds, the derivative
bound supplies an arbitrarily short rational right chord. If either
threshold fails any right endpoint in the window suffices.
[`endpoints_iff`](SectorGap/WindowExact.lean) proves equivalence
under `Relative`. Thus changing from the limiting sign to the pair
test adds no uniform analytic assumption.

[RelativePanel](SectorGap/RelativePanel.lean) also allows the
[finite current test](finite-currents.md) at $u$ in place of
the chord. `mixed_iff` proves that this alternative is interchangeable
with the raw test. The implication from raw endpoints uses no current
panel argument.

## Returning to the selected trajectory

[BoxTranslation](SectorGap/BoxTranslation.lean) identifies the raw
integrals on $(i+1,N,x)$ and $(i,N+1,x-D_N)$ exactly. The ratio
is identical, and the energy on the latter is $81$ times the former.
[ShiftDisk](SectorGap/ShiftDisk.lean) applies the common multiplier
argument on the intersection. A witness on the shorter period gives
$H'\le B_0+81H$ in [StripTransport](SectorGap/StripTransport.lean).
Each displacement is at least $d>0$, so [Bands](SectorGap/Bands.lean)
extends the sign in finitely many steps. [TwistStrip](SectorGap/TwistStrip.lean)
first obtains uniform comparison at each fixed period by compactness.
This permits a cutoff-dependent displacement.

In the other direction a witness on the longer period gives
$w_{i+1,N}(x)-w_{i,N+1}(x-D_N)\le 3D V_{i+1}$, with $D$
the witness cost from `Count`. Equality of bare couplings forces
this same displacement. This pays `Recon.ScalarShift`. The first
four tests also give the remaining size, twist and small-box estimates.
The two coupling controls follow from the schedule.

`SlopeSelection.lattice_limits` supplies a common cutoff $c$ and
period sequence $q$ before $x$ is chosen. For almost every $x$ one
further period subsequence $p=q\circ j$ has bounded deficit and
vanishing limiting energy. `SlopeSelection.endpoints` gives
`Energy.Choice` and the vacuum lower bound on this same trajectory.
[BufferLower](SectorGap/BufferLower.lean) transfers the bound to
every ordinary subtraction on the original disk. Only the proposed
new subtraction needs its witness there. No witness is silently
moved to the smaller disk. Countably many full-measure conditions
$G_n$ are intersected on the original cut. The selected
[programme](quartic-order.md) must still be supplied there.

These five tests and the programme are open for the actual
interacting family. The proof is conditional. Neither the
concentration of zeros, the magnetic estimate, the sign, the
nonzero marked pair nor the full reconstruction follows from the
bare running formula.
