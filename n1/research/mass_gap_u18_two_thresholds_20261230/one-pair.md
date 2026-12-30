# A single ordered pair for the anomaly

The regulator has two separate jobs in this argument. This note
concerns **anomaly nonvanishing in the mixture**. For the exclusion
of the free Majorana models in almost every sector see the
[two-point argument](two-points.md) or the [reflected price](finite-price.md).
The time-axis option of the two-point argument also derives the
probe in this note.

## 1. A finite test with no prescribed coefficient

Fix the mass-zero prescription $R=\mathrm{zeroRen}(X)$. On each
convergent subgrid of periods and cutoffs choose one ordered compact
test pair $f,g$ and one pair $V,W$ of lattice names. The named chiral
and conjugate scalars are always eligible. One can also use any pair
of labels of dimension at most three that are even under lattice
parity. Keep all four choices fixed throughout this test.

For $m\in\mathbb N$, put $r_m=\exp(-m)$. At the selected period
and cutoff let

$$
 a_m(i,N)=r_m^{-2}\,
  R.\mathrm{corr}_{i,N}\big((V,W),(f_{r_m},g_{r_m})\big).
$$

Here $f_r$ is the dilation in `LatticeDag.Charges`. All centering and
smearing conventions are those of the selected regulator. Use the
ordered filter `boxes`. An eventual statement means that for all
sufficiently large $i$ it holds at all sufficiently large $N$, where
the cutoff threshold may depend on $i$. A frequent statement means
that for arbitrarily large $i$ there are arbitrarily large $N$.

[`Probe.Cut`](SectorGap/Probe.lean) requires exactly the following
two tests of this one word.

1. For each $\varepsilon>0$ and all sufficiently large $m$, frequently
   in the boxes one has $|a_m(i,N)|\le\varepsilon$.
2. For every $C\in\mathbb R$ and $0<\sigma<1$, for arbitrarily large
   $m$, frequently in the boxes one has
   $C\sigma^m\le |a_m(i,N)|$.

The upper and lower tests can use different boxes. There is no
phase, universal kernel, prescribed logarithmic power, lower bound
at every radius or convergence rate in this input. The alternative
`all_paths` allows a proof on all strictly increasing pairs of index
maps without first checking convergence.

## 2. Why using frequent boxes suffices

The ordered-word limits already give, for each fixed $m$, a limit
$a_m$ in the indicated filter. Positivity of $r_m$ preserves time
ordering. [`seen_iff`](SectorGap/Slow.lean) and `cut_iff` show that
the two requirements are equivalent to

$$
 a_m\longrightarrow 0,\qquad
 \forall C,\ 0<\sigma<1,\quad
 C\sigma^m < |a_m|\ \text{for infinitely many } m .
$$

For the first implication take $\varepsilon/2$ in the upper estimate
and $C+1$ in the lower one, then pass to the appropriate closed
interval. For the reverse implication use the strict margin in
each limiting inequality. In particular, a single isolated spike
on a correlated sequence of cutoffs and radii would not suffice.

[`agree_of_plain`](SectorGap/ZeroLift.lean) uses mass comparison
on the unrefined ordered words. [`UV.paths`](SectorGap/UVBuild.lean)
takes each selection back across that agreement with precisely the
same periods, cutoffs and limiting moments. This makes the probe
available before deriving the anomaly and before disintegration.
There is no inference from the existence of a later nonzero sector
to the validity of the finite test.

The old `Decay.RunningWitness` implies `Charges.LogLower`. Given the
named fields and zero vacuum energy, this gives
$m^2a_m\longrightarrow b\ne0$ on the grid for some tests of the
named pair. `Probe.of_log` and `Probe.of_running` show this suffices.
Indeed, $m^2\sigma^m\to0$ for any $0<\sigma<1$. Conversely even
$a_m=(-1)^m/(1+m)$ satisfies the two qualitative conditions
without such a limit. This scalar example only separates the
conditions on sequences.

## 3. The dilation contradiction

The finite-dimensional dilation argument is adapted from Claude's
[MatrixFlow](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/MatrixFlow.lean),
[Dilation](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Dilation.lean)
and [Halves](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Halves.lean).
The upstream reconstruction of the charges, the derivation of the
dilation action and the estimate on the small cluster still enter
the proof.

Suppose both anomaly products vanish. Then the stress tensor is
traceless. On the even part of the dimension-three filtration there
is a common linear dilation endomorphism. For the chosen $f,g$ take
all pairings of a basis with itself, rescaled by $r^{-2}$, to form
$F(r)$. The stress-flux identity gives

$$
 r F'(r)=M F(r)+E(r),\qquad \|E(r)\|\le C r^\gamma,\quad \gamma>0 .
$$

[`UV.incompatible`](SectorGap/Dilation.lean) uses the original
compactly supported cutoff identity and the error estimate for
*all* these entries. Only the single component $\ell(F(r_m))=a_m$
is required to tend to zero. The linear functional $\ell$ is
constructed by expanding the two chosen fields in this basis.
For the named pair use chirality and the scalar identities. For
other allowed pairs use the exact dimension image and the lattice
parity identity.

[`Probe.no_slow`](SectorGap/Discrete.lean) changes variable to
$\log r$. After dropping finitely many radii the homogeneous
one-step matrix is constant and the error is exponentially small.
The existing `LatticeDag.Flow.small_component` then gives
$|a_{m+N}|\le L\sigma^m$ for all $m$, for some $N,L$ and
$0<\sigma<1$. Use $C=L/\sigma^N$ in the lower test. This is the
contradiction, including the finite shift. No spectral assumption
on $M$ is used.

The mirror identity makes either vanishing product imply both.
[ChargeGrid](SectorGap/ChargeGrid.lean) therefore supplies both
nonvanishing products internally. [ChargeFacts](SectorGap/ChargeFacts.lean)
uses these in the original trace-balance and current-multiplet
argument. The probe is an outstanding estimate on the actual lattice
law. Proving this implication supplies no numerical evidence for
the estimate itself.
