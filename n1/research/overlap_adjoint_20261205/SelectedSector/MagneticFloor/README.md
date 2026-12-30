# Magnetic positivity, winding sums and reflected cuts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap D01.2, E14.2, U1.U03 and U1.U05.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3d33ae40ba5152704ccb1af67692cca728fc53b7) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/809624295f3c3eb8d3dd68b85ec6b22bd688ee6a) · [Internal AI review](REVIEW.md).

## 1. Strict positivity on the original finite magnetic lattice

For the flat covariant shifts $T_0,T_1$ in the two twisted axes, [the period identity](FluxCycles.lean) is

$$
(1+T_0^n)(1+T_1^n)=0.
$$

Indeed the adjoint holonomies are $\operatorname{diag}(1,-1,-1)$ and $\operatorname{diag}(-1,1,-1)$. The [kinetic kernel](FluxKernel.lean) has $T_\mu^2v=v$. The period $n$ is even, so $4v=0$. [Normality and the binomial comparison](FluxOverlap.lean) give invertibility of the massless overlap at the flat field. [Congruence](FluxVac.lean) gives nonvanishing of the ordered Pfaffian there. Its sign uses the independent orientation and flux calculation in [Recon](../../../reconstruction_leaves_20261230/Recon/Proof/FluxNonneg.lean). The weighted integrand is continuous, nonnegative and strictly positive on an open set of positive link Haar measure. Thus [flux_massless_pos](FluxMassless.lean) gives, for every admitted geometry and real bare coupling $\beta$,

$$
\mathcal Z_P(n,\beta,0)>0 .
$$

[An independent proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ff84782e91436020918149ebdff463471eeea233) on main reaches the same conclusion. This finite result fills the exceptional cutoff prefix, including $N=0$. Under the disk estimate **PartitionSize**, [small_boxes_iff_pointwise](FluxCompact.lean) reduces **SmallBoxes** to

$$
\forall i<k,\quad \forall\delta\in I,\quad
\exists b>0,\quad \forall N\text{ sufficiently large},\qquad
e^{-w(\delta,i,N)}\mathcal Z_P(\delta,i,N)\ge b .
$$

The prefix, the initial $b$ and the starting cutoff may depend on $i,\delta$. The disk estimate gives equicontinuity. Compactness and the finite set of periods give the uniform constant.

## 2. Conditional comparisons at fixed physical period

[Projection of a lifted winding path](PathCover.lean) onto an axis crosses all $n$ residues, so $k$ balls of radius $r$ covering its projection obey $n\le k(2r+1)$. With $r_{s+1}\le2r_s$, the [weighted row estimate](WindStep.lean) uses $b=L_1/2>1$ and $c=a n_0 3^i/(2r_0+1)$ for the spare exponential rate $a>0$. For nonnegative distances $d_s$, level cost $D\ge0$ and remainders $r_j$ in [the descent lemma](WindIteration.lean),

$$
\begin{aligned}
d_N&\le r_N,\qquad d_s\le e^{D(s+1)}d_{s+1}+r_s,\qquad s<N,\\
e^{Ds^2}d_s
 &\le\sum_{\substack{s\le j\le N\\\text{levels}}}e^{Dj^2}r_j,\\
r_j=B e^{-c b^j}
&\Longrightarrow
d_s\le e^{-c b^s/2}
\sum_{\substack{j\ge0\\\text{levels}}}B e^{Dj^2-c b^j/2}.
\end{aligned}
$$

[CoveredRows](CoveredRows.lean) requires the two original and auxiliary winding bounds, the common analytic estimate along each comparison line, and convergence at each fixed level of the antiperiodic comparison and the numerical errors. [Fixed-level descent](FixedLevel.lean) chooses the terminal level first and then takes $N$ large. For the [scalar sums](WindingTotals.lean) the extra factor $(n_0 3^i L_1^s)^4$ leaves the last series summable. A separate mixed-difference estimate is unnecessary. [OrderedPair](OrderedPair.lean) uses the same multilinear maps on the two inputs including the factorials and order.

For an odd half-matrix $x$ and the parity involution $d$, the [two embeddings](DoubleEmbedding.lean) have

$$
L(x)=-\mathrm i\,\overline{xd}\otimes 1,\qquad
R(x)=\bar d\otimes x,\qquad
\mathrm iL(x)R(x)=\bar x\otimes x.
$$

Only exit channels receive the [negative adjoint diagonal](GradedBoundary.lean). The [completed square](ConeGenerator.lean) for the even halves gives

$$
t^{-1}(1+tL)(1+tR)=t^{-1}+L+R+tLR .
$$

[Shift the exponential](ConeHeat.lean) by the scalar $t^{-1}$, multiply by $e^{-u/t}$, then let $t$ decrease to zero. The [Wilson collar](FaceCollar.lean) is retained. The [four successive cuts](FourTurns.lean) require a common sequence of five scalar readings. Given this comparison for a [countable dense list](TwistInterval.lean) and **PartitionSize**, the resulting upper inequality is uniform on the real interval for each period.

For a terminal word cost bounded by $w<\log 2$, the [factorial identity](FlatPrice.lean) bounds the nonconstant series by $e^w-1$. At a held configuration with scalar exponent at least $e$, [the lower bound](FlatReading.lean) is

$$
e^{e}\,\operatorname{flatVolume}(n)(2-e^w)>0.
$$

[Patch survival](FlatPatch.lean) allows errors tending to zero in measure on a positive-measure patch along a further subsequence of every cutoff sequence.

## 3. Scope and failed shortcuts

[MagneticChoice](MagneticChoice.lean) composes these implications with [the same stationary family](../MatchedScale/README.md). The [review](REVIEW.md) identified a degeneracy in each existential test. A site functional can encode the desired scalar. The projected path can be unrelated to the recorded support and the four planes can be chosen to match intermediate scalars. A unit Haar kernel with freely chosen scalar extraction can satisfy the formal patch test. These tests alone do not identify the corresponding physical histories or establish a strict weakening of the original estimates.

The full signed regular and forced history, fitted corrections and offsets, actual source and line estimates, identification of the reflected auxiliary integrals, and magnetic patch survival still require proof. **EnergyGrowth** and **EnergyNonneg** are separate inputs. There is no score request.

## 4. Sources and replay

[Vacuum energy, §§1–3](../../overlap_vacuum_energy_zero_dec26.md), blob **d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**, and [First boxes](../../overlap_division_small_dec24.md) at the input commit. [Source roster](sources.tsv) and [historical GoT manifest](../../../mass_gap_d01_residual_plus_transfer_20261230/inputs.py). The two distinct SpinRead sources retain their original bytes. After comparison with Git, the verifier stages the trace module under SpinTrace.SpinRead and qualifies only the first import in SpinScalar and SpinDivide. ColorRead keeps the magnetic grid module.

Use full Git history and the [parent toolchain](../README.md) with Lean 4.19.0. From the repository root run

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MagneticFloor
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --out /new/private/magnetic
~~~

The author ran the source audit and the strict build at [the corrected proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/97ff76043f610c1a02e358ecce8832ceb2e1b8e8). The initial driver rejected an extra tactic suggestion in [FluxOverlap](FluxOverlap.lean). The [reviewed correction](REVIEW.md#proof-and-pin-addendum) sorts additive terms explicitly. The private resumed build retained 69 source-identical local reports, checked the other 11 with `-j1 --trust=0 -DwarningAsError=true` and matched all 274 reports under joint imports. Of 3,040 upstream objects, 2,977 came from source-identical private builds and 63 were rebuilt in the dependency stage. All inherited bytes were compared with that stage. The two historical statement files were rebuilt separately and matched.

| Author check | Result |
|---|---|
| Individual and joint readings, SHA-256 | `953d5658a521870827d680f27b65a3f2f72544e4a587e61b7353d722eeee69e9` |
| Kernel driver, SHA-256 | `5cf7bd6fa6bcc504e3d20351725d355a7f1daf383c57c2ce5ec5a9797c0940b7` |
| Kernel replay | 3,121 project modules, 11,065 with libraries, 80,417 constants, 274 named roots accepted |
| Historical conclusion | `GoT.gapOfTheory : GoT.Stmt.Root` with `propext`, `Classical.choice` and `Quot.sound` |

For a separate replay use `--replay-only` with the completed stage in place of `--out`. The historical conclusion retains its own hypotheses.
