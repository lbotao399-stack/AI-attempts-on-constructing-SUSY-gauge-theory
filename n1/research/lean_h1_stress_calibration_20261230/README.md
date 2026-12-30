# Calibrating the stress from three positive settings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Mass-gap conclusion](Calibration/Gap.lean) · [Proof replay](REPLAY.md) · [Fixed-coefficient parent](../lean_h1_vacuum_stress_20261230/README.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for this H1 conditional reduction on 30 December 2026. Import `Calibration.Gap` and open `XuGap.Calibration`.

The input of [gap_from_three](Calibration/Gap.lean) specifies **no stress coefficient**. It replaces the fixed coefficient, its nonvanishing and its normalization test by a single binary sequence. Three positive stress settings suffice for each of the two vacuum columns scheduled at a radius. All other hypotheses of the parent gap reduction are retained.

## Data and theorem

Work with the same continuum sector, chart, parity, tensor basis, coverage of the field labels and dense sequence of centers as in [vacuum stress recognition](../lean_h1_vacuum_stress_20261230/README.md). A test $i$ specifies a grade, basis element, momentum component and center. At integer radius $n$ use the original compact shrinking sample and time window. Write $v_i(n,\kappa)$ for the vacuum column of the error in the commutator between the measured stress and the required translation action. This is the parent's [entry](../lean_h1_vacuum_stress_20261230/VacuumStress/Quadratic.lean). A radius clears a test if it exceeds the [support bound](../lean_h1_local_stress_sampling_20261230/README.md) for its center.

Fix any heat time $t\ge0$. For two tests $i,j$ at cleared radii $n,m$ define

$$
 Q(r)=\|e^{-tP_0/2}v_i(n,r^{-1})\|^2+
       \|e^{-tP_0/2}v_j(m,r^{-1})\|^2 .
$$

The data are the three sums $u=Q(1)$, $v=Q(2)$ and $w=Q(3)$, with stress coefficients $1,1/2,1/3$ respectively. The heat squares are the real parts of the corresponding vacuum pairings at time $t$. Compute

$$
 A=(w-2v+u)/2,\qquad B=(-5u+8v-3w)/4,\qquad C_0=3u-3v+w,
 \qquad L=C_0-B^2/A .
$$

Use $L=C_0$ at $A=0$. Here $L$ is the [loss](Calibration/Cost.lean). The [criterion](Calibration/Test.lean) gives an equivalence between the following statements.

1. For every pair $i,j$ (including repeated tests), every $\epsilon>0$ and every $N$ there exist $n,m\ge N$ with $L<\epsilon$.
2. There is a **single** real $\kappa\ne0$ satisfying [weakNormalization](../mass_gap_h1_native_point_transfer_20261228/WeakNormalization.lean) on the original compact word tests.

The first condition allows the two radii to vary independently. We can impose clearance by increasing $N$. In fact success implies $L=0$ at **every** cleared pair of radii. Failure implies there are two fixed tests, a positive number and a cutoff beyond which the loss is at least that number for all choices of both radii. These conclusions use exact data.

## Why an unrestricted fit works

1. The [FZ tensor](Calibration/Tensor.lean) is linear in $r=\kappa^{-1}$, including the trace correction. The [error column](Calibration/Columns.lean) is affine in $r$ since the translation term stays fixed. The [change of time window](../lean_h1_vacuum_stress_20261230/VacuumStress/Window.lean) holds at each cleared radius for all real $r$. At $r=0$ Lean uses $0^{-1}=0$, giving zero stress. This convention is used internally. All three measured coefficients are positive.
2. [Interpolation](Calibration/Curve.lean) and the [Hilbert norm identity](Calibration/Least.lean) give $Q(r)=Ar^2+2Br+C_0$. The two nonnegative squared slopes sum to $A$, so $A=0$ forces $B=0$. The minimum is exactly $L$, achieved at $-B/A$ with the same zero convention. [Three](Calibration/Three.lean) proves these identities on the actual heat readings.
3. For each pair, [extract](Calibration/Pairs.lean) supplies a sequence of increasingly late fits. The real parameters can depend on both tests, the tolerance and the cutoff. A fixed finite energy cut factors through the observation. In particular it factors through the heat operator by a bounded inverse on that band. [Moving](Calibration/Moving.lean) applies this to each successful sequence. No uniform inverse in the energy cutoff is required.
4. For any fixed cut and any left vector, the scalar coefficient of the moving error has a [limit](Calibration/Limits.lean). One can evaluate the density at the center using a fixed enclosing wall. Write the limiting affine function as $rX+Y$ for these [coordinates](Calibration/Readings.lean). If some test and coordinate have $X\ne0$, always pair with this test. The [one nonzero slope](Calibration/Slope.lean) forces every such sequence of real scales to converge to $\operatorname{Re}(-Y/X)$. Hence the same number zeros all the partner limits.
5. If every limiting slope vanishes, multiplying it by an unbounded parameter needs care. [Difference](Calibration/Difference.lean) recovers exact equality of the two fixed-coefficient columns from the equality of their limiting coordinates. It uses the continuity of both local densities, density of centers inside an open cone and convergence of the energy cuts. Thus the entire column becomes [independent of the fitted parameter](Calibration/Identify.lean) after clearance. [Match](Calibration/Match.lean) then gives $Y=0$ for all tests.
6. Vanishing limiting coordinates yield exact columns by compact recovery. The [original word identity](Calibration/Recover.lean) follows from vacuum separation and label coverage. If this supplies coefficient zero, every compact smear commutes with the time generator. Its vacuum vector lies in the zero-energy space by the high-energy inequality and right continuity of cuts. The [vacuum projection and polynomial separation](Calibration/Ground.lean) make each such smear scalar. Then [every coefficient works](Calibration/Collapse.lean), so one can take $1$.

The underlying [pair theorem](Calibration/Recover.lean) also works with a sequence of bounded linear observations through which every fixed energy cut eventually factors by a fixed bounded operator. The heat setting is used to express the result by three scalar sums.

## One measurement schedule

Choose any injection $e$ of ordered test pairs into the natural numbers. This exists for a countable layout. At integer radius $n$ use the pair numbered by the exponent of two dividing $n$, if present. Both tests now use the same radius. Set $s_n=\min(1,L)$ when both clear and $s_n=0$ otherwise. The [schedule](Calibration/Schedule.lean) never needs to measure a test before clearance.

For any nonnegative tolerances $\eta_n\to0$, [bits](Calibration/Bits.lean) proves that $\{n:s_n>\eta_n\}$ has natural density zero exactly when a common nonzero coefficient exists. In case of failure a fixed pair witnesses it on every sufficiently late visit. [Frequency](Calibration/Frequency.lean) also gives the equivalent condition of arbitrarily late arbitrarily small prefix means. For that test one may perturb the reconstructed scores by errors with sublinear cumulative sum.

The stated robustness concerns the reconstructed score. The unregularized quotient need not be stable under perturbations of the three input readings near zero curvature. This check has no finite stopping rule. The [application](Calibration/Gap.lean) assumes the other continuum, tensor, Ward, exterior, Wilson, collision and surface inputs, and the specified test data. The derivation supplies neither a lattice realization of those inputs nor an unconditional mass gap. No scoring change is proposed.
