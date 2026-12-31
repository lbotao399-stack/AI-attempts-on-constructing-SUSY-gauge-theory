# The energy sign from finite current readings

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · U1.U10–U13 and U1.U18 · adjoint overlap

## A test on one actual lattice

[RelativePanel](SectorGap/RelativePanel.lean) is an optional
alternative to the [two real ratios](ratio-windows.md). All its
data can vary with the inspected point. It uses the same box,
coupling, cutoff, renormalization and response $a$ for its seven
rows, trace contrast and reflected pair. In particular it needs
no transfer estimate on a sequence of normalized currents. The
zero-mass stress conventions and the charge calibration come from
[#2302](../lattice_gap_charge_calibration_20261230/) at
`45f55bfccafff3ef7bada9b9412e876b29fdabe8`.

### Normalization

Use [the two actual currents](SectorGap/NamedColumn.lean) $S,T$
in the lattice conventions, with axis $\mu-1$ and the upper spin
slot. Their barred entries are $-\mathrm{sg}_\mu$ times the lattice
reflection. The coefficients are the two entries of
`ChargeCalibration.column p w`. The [one component test](SectorGap/CurrentBox.lean)
of the time component and spin zero modulo `freeNull` is equivalent
to the two coefficient equalities, by `LatticeSymm.current_unique`.
These identifications use the symmetry data at
`69741617af3ad3a14c29454b15122bd1d0c7cca6`.
The box uses the exact ordinary means for this renormalization.

Write $w=(\sigma,\tau)$ with unit norm, $g$ for `gain p`, and
$v=(S,T,Z,SS,ST,TS,TT)$ for the seven readings after physical
rescaling. [CurrentRepair](SectorGap/CurrentRepair.lean) corrects

$$
d=\sigma S+\tau T,\qquad
e=\mathrm{flux}(w,v)-aZ/g
$$

by subtracting $\bar w_jd$ on the first two rows and
$w_i\bar w_j e$ on the four matrix rows, leaving $Z$ fixed.
The exact corrected rows satisfy conservation and the flux identity.
The correction costs at most $\max(|d|,|e|)$ in the row test.
[Measured.calibration](SectorGap/CurrentTolerance.lean) uses the free
comparison and the remaining error budget to give
$a\ge b.c\,g/4>0$. This inequality concerns this same measurement.
An arbitrary change of normalization of the stress would invalidate
its use below.

### Stress

Let $r=P/A>0$, $V=L_i^4$, $c=\pi^2/3$ and let $q$ be the actual
plateau charge in [FluxWords](SectorGap/FluxWords.lean).
Take the trace $Q$ in `polyDim 8`. [ScalarTrace](SectorGap/ScalarTrace.lean)
uses $Q/4$ on the four diagonal entries, zero off the diagonal,
zero common scalar and slope $-c$. For a general stencil let $T$
denote the magnetic stress minus $r$ times the ordinary stress,
and $D=\mathrm{err}_P-r\,\mathrm{err}_A$. The following identities
hold before any limit, with $x$ the stencil coefficient.

$$
-\mathrm{speed}\,\mathrm{sample}=xT+D,\qquad
D_{\rm std}=(x+c)T+D.
$$

The common scalar cancels. Only the trace and the combined remainder
enter [Trace](SectorGap/CutoffTrace.lean). At unit speed its tests are

$$
|aT-4rVq|\le 4rV\delta,\qquad |aD_{\rm std}|\le c(4rV)\delta.
$$

Hence $|ae_{iN}-q|\le 2\delta$ for the exact lattice energy.
`Trace.of_parts` also permits four separate diagonal bounds and
three remainder contributions with the indicated factor of three.
The trace reduction follows the physical contrast described in
[packet 210, sections 1–3](../native_referee_source_packet210_20261231/actual-AP-P-stress-trace-and-dense-coupling.md)
at `c97fa2933`. Only the finite algebra is used here.

### Reflection

[Three.signal](SectorGap/CurrentPanel.lean) uses three positive-time
tests and the [signed dilation weights](current-sign.md) $3,-3,1$.
For each of two spins take the real part of the full weighted sum
over all nine pairs of the reflected and original time current.
The assumptions are a lower bound $-\zeta/2$ for each spin, error
at most $\zeta$ on their sum against the specified flow average,
and $C/n\le\zeta$ in the flow estimate. The proof of
[PanelAt.upper](SectorGap/CalibratedSign.lean) gives
$-q\le (49\cdot1730+2)\zeta=84772\zeta$. The signed form uses all
cross terms. Positivity of three individual diagonals would not suffice.

The single budget

$$
2\delta+84772\zeta\le\varepsilon\, b.c\,g/4
$$

therefore gives $-e_{iN}\le\varepsilon$. This permits a response
tending to zero, provided the errors decrease with it. The
[window theorem](SectorGap/WindowExact.lean) allows this certificate
at some probes and direct ratio differences at the others.
The trace, Ward, and reflected estimates remain physical hypotheses.

## Alternatives when retaining the original smaller analytic disk

There are two routes on $[0,2C]$ with radius $16C$. Both use the
actual [running path and box translations](ratio-windows.md).
Here the upper-half estimates follow from the lower half $x\le C$.

* [CalibratedCells](SectorGap/CalibratedCells.lean) takes the two
  positive limits $D=\lim Y$ and $r=\lim P/A$ inside the strip.
  `Thin` asks for experiments and contact limits at common levels
  with $(\nu_{\rm cell}+1)\mathrm{volume}(n_0,k)$ arbitrarily small.
  For the sign, [LinkedOn](SectorGap/Linked.lean) takes a sequence of
  periods with bounded deficit and fixes a cell before requesting a
  tolerance. For each tolerance one member must supply a common
  experiment, contact and trace on a refinement, with one reflected
  reading on that refinement. [CellFloor](SectorGap/CellFloor.lean)
  gives a uniform positive lower bound for $a$ on the sequence.
  The trace identifies $e=-m/a$ and the reflected reading bounds
  $m$ from above. This proves the sign with no common convergence
  rate over the cells. See `conditional_of_cells` and
  `conditional_on_strip`.
* [OrdinarySamples](SectorGap/PlainFamily.lean) requires only finite
  readings. For each $\eta>0$ fix the costs. For each deficit bound
  $K\ge0$ and error $\varepsilon>0$ choose a period threshold $I$.
  For each $i>0$ choose a mesh order $m_N\to\infty$ before the
  ratio floor $\gamma>0$. Eventually test every right endpoint
  $(k+1)C/(m_N+1)$ with $0\le k\le m_N$ passing both floors.
  [Direct](SectorGap/PlainCutoff.lean) uses ordinary centered
  expectations. The two currents have weight seven. The
  [seven ordered readings](SectorGap/PlainReadings.lean) coincide
  with the ordinary ones for the prescribed outside labels of
  weight at most eight.
  With $W=e^{\eta K/2}$ the single [transported column](SectorGap/ColumnTransport.lean)
  has residual at most $\Lambda_0/2$ and
  $\|H(\mathrm{vector}\,w)\|^2 S^2 h^2\le d.\mathrm{budget}\,W$.
  No transverse operator norm is imposed. This gives
  $a W\ge d.\mathrm{floor}=d.\mathrm{free}.c\,d.\mathrm{initial}/(16d.\mathrm{budget})$.
  The entry cap $d.\mathrm{cap}\,W$ gives the bound
  $(4d.\mathrm{cap}+2)W^2/d.\mathrm{floor}$ for absolute energy
  at tolerance one. For $i\ge I$ the additional reflected test
  gives $-e_{iN}\le84774\varepsilon W/d.\mathrm{floor}$.
  [MovingProbes](SectorGap/MovingProbes.lean) passes to the same
  limiting triple, with slack in the deficit cap. See
  `conditional_of_cutoffs`, `conditional_of_plain` and
  `conditional_of_corrected`.

The calibration estimates are solely preselection hypotheses.
The later programme uses its own prescribed common normalization
and cannot borrow an independently tuned finite reading.
[check_cells.py](check_cells.py) and [check_calibrated.py](check_calibrated.py)
check rational examples, transport constants and the signs.
