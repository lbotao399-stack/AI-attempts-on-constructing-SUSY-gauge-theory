# Vacuum selection with two moving cutoffs

[Guide](README.md) · [Selection from current measurements](MEASURED.md) · [Disk estimate](DISK.md) · [Euclidean flux criterion](FLUX.md) ·
[Common signed sequence](ASSEMBLY.md)

The following conditional theorem addresses the last part of the
[selection argument for Step 30(a)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e34fd4259/paper/notes/vacuum-selection.tex#L49-L59).
It distinguishes the small-box normalization, the exact scalar
derivative, the comparison of two descriptions of a bare lattice and
the required control of exceptional parameters.

## Main conclusion

For every prescribed countable collection of offset schedules
$\ell_j(i)$,
[`Selection.Matching.select`](ChargeLimit/VacuumSelection.lean)
gives the following statement for Lebesgue-almost every single displacement
$x\in(a,b]$. There exists a strictly increasing sequence $i_n$, **common to
all schedules**, with finite constants $C_j$ such that
\[
 H_{i_n}^{\ell_j(i_n)}(x)\le C_j,\qquad
 |e_{i_n}^{\ell_j(i_n)}(x)|\le C_j/(n+1)
 \quad\text{for every }n,j .
\]
One may take all constant offsets and include moving offsets in the same
list. The schedule list precedes the choice of $x$. The bounds depend on
$x$ and on the schedule. There is no rate in the original volume index.
[`Selected.energy` and `Selected.further`](ChargeLimit/SelectedPeriods.lean)
give convergence to zero and stability under further subsequences.
`Matching.choose` gives existence since $a<b$.

## Precise hypotheses

At period index $i$ and offset $\ell$ the [box data](ChargeLimit/VacuumPressure.lean)
consist of a ratio $r$, energy $e$, deficit $H$, positive volume $V$
and positive scalar $k$. The intended ratio is the twisted periodic
partition function divided by the antiperiodic one. The scalar $k$ includes
the factor four multiplying the paper's $\kappa$.

* $r$ is continuous on $[a,b]$, with $r\le1$. The energy is integrable.
  On the open interval wherever $r>0$ require $r'=-kVer$.
* [`Matching`](ChargeLimit/MatchedVolumes.lean) fixes $m\ge1$, $0\le\rho<1$
  and $0<k_-\le k\le k_+$. For the first $m$ indices
  $r_i^\ell(b)\ge\exp(-C V_i^\ell)$ uniformly in the offset. Match
  $(i+m,\ell)$ to $(i,\ell+1)$ by
  \[
  V_i^{\ell+1}=\rho V_{i+m}^\ell,\qquad
  r_{i+m}^\ell(b)=r_i^{\ell+1}(y)
  \quad\text{for some }y\in[a,b].
  \]
  In the note, $m$ is the period shift $kK$ and $\rho=L^{-4K}$.
  Only the endpoint comparison is required.
* [`Deficit`](ChargeLimit/DeficitSign.lean) requires
  $\int_{(a,b]}\exp(2\eta H)\le M$ with the integrand integrable,
  and $|e|\le K\exp(\eta H)$ on a full-measure acceptance set,
  for fixed $\eta,K>0$. The acceptance set may depend on both indices.
* [`Sign`](ChargeLimit/DeficitSign.lean) requires every **convergent**
  scalar energy sequence with strictly increasing periods, arbitrary
  offsets, accepted displacements and a common upper bound on the deficit
  to have nonnegative limit. It imposes no sign on any individual box.

## Proof

[`LogRate.positive`](ChargeLimit/NoRatioZero.lean) first eliminates ratio
zeros. In a positive interval ending at $b$, the fundamental theorem of
calculus gives
\[
 \log r(x)\ge\log r(b)-kV\int_a^b|e(s)|\,ds .
\]
If $r(b)>0$ and $r$ ever failed to be positive, take the largest such
point. The lower bound from the right contradicts continuity there.
Induction in the period index now gives positivity throughout every box.
The derivative identity was only used where the logarithm was defined.

Write $u=-V^{-1}\log r$ and $N=\int_a^b e^-$.
On every fixed deficit sublevel, compactness in a bounded real interval
and `Sign` give $e\ge-\varepsilon$ uniformly for all large periods.
Outside the sublevel $H\le\eta^{-1}\log(K/\varepsilon)$,
$|e|\le\varepsilon\exp(2\eta H)$. Thus
[`Deficit.vanishes`](ChargeLimit/DeficitTail.lean) gives
$\sup_\ell N_i^\ell\to0$. The same moment bounds control all the initial
negative areas.

Integration now gives $0\le u(x)\le u(b)+kN$ and
$\int_a^b|e|\le u(b)/k+2N$. Matching implies
\[
 u_{i+m}^\ell(b)
 \le\rho\,u_i^{\ell+1}(b)+ k_+N_i^{\ell+1}.
\]
The [shifted recursion](ChargeLimit/VolumeRecursion.lean) first bounds
all $u_i^\ell(b)$ and then iterates on a tail where the additive error
is small. Both [pressure and absolute energy integral](ChargeLimit/PressureLimit.lean)
tend uniformly to zero. This argument gives no pointwise lower bound
on the unsuppressed ratio independent of the volume.

Finally choose increasing $i(n)$ so all absolute energy integrals are
at most $1/(n+1)$. Sum
$(n+1)|e|+\exp(2\eta H)$ over $j\le n$ at the prescribed offsets, with
weights $2^{-j}$. The integrals are bounded by $2(1+M)$.
[Fatou's lemma](ChargeLimit/FatouSelection.lean) gives finite lower
limit almost everywhere. Along a further subsequence of bounded sums
each [fixed summand is bounded](ChargeLimit/CommonCosts.lean).
The exceptional sets can be discarded simultaneously by countability.

The argument does not identify either partition function, establish the
trace identity, prove positivity of limiting vacuum energies or construct
the low-field maps. Those physical facts still have to supply the inputs
for the same fitted regulators. The result concerns the specified vacuum
energy density, with no additive adjustment to a reconstructed Hamiltonian.
