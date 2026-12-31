# A common chiral square and the gap in selected sectors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2, Xu U1.U18.
Li Botao, human operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
Use the [pinned sources](donors.tsv) at **ef083efa9c08d5c0c2d8f20c0bf998b4bed200af**.
The [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/59a75465aec1fb262a44fa7a10b1869b2fb19b73),
[fitted trajectory](Running/README.md), [finite fields and volume shift](Representatives/README.md), [matched scales](MatchedScale/README.md), [magnetic positivity](MagneticFloor/README.md), [endpoint moments](EndpointMoments/README.md), [current bounds](CurrentBalance/README.md), [occupied transfer](GroupedPaths/README.md), [signed coefficients](SignedRows/README.md), [retained paths](RetainedPaths/README.md), [connected occupied support](OccupiedCover/README.md), [physical sends](PhysicalKeys/README.md), [canonical comparison products](CanonicalBlocks/README.md), [the inherited exterior exponential](ConnectedGas/README.md), [principal and companion selections](Guarded/README.md), [held derivatives](InteriorJets/README.md), [varying Wick rows](WickJets/README.md), [normalized marginal](KernelJets/README.md), [physical change of variables](HeldChart/README.md), [selected Gaussian columns](WindowJets/README.md), [physical windows and the Gram floor](PhysicalWindows/README.md), [rooted predictor](PatchGap/README.md), [centered copies](AxialCopies/README.md), [frozen logarithm](FrozenLog/README.md), [tree-slice agreement](TreeSlice/README.md), [local curvature and predictor derivatives](LocalRows/README.md), and [lifted path and source estimates](SourceWeights/README.md) distinguish exact identities from conditional applications. No grade change is requested.

## 1. What the two finite readings determine

[Primary.direct_selection](DirectSelection.lean) uses one preselection representation and one table of antiperiodic (AP) lattice insertions per regulator.
Write $\Omega$ for its normalized continuum vacuum and $S$ for its joint spectrum. For the even chiral label $s$ and real compact test $a$ of integral one, take the ordered pair vector and its vacuum expectation

$$
v=\operatorname{ordered}((\mathrm{false},s),a,a),
\qquad \xi=\langle\Omega,v\rangle .
$$

The projection $S.\mathrm{cut}\,0$ includes the whole ground space.
Fix both smoothing indices $h,k$. Let $f_2(d,t)$ be the normalized AP origin pair at physical period $d$ and cutoff $t$.
Let $f_4(n,d,t)$ use the reversed adjoint pair first, an extra middle wait $n$, and the same pair last.
[SlabLimits](SlabSmear.lean) requires convergence for every placed ordered list to the specified smeared heat word. In each case the cutoff is removed first at each sufficiently large fixed period, then the period increases.

[GroundSlabs](GroundSlabs.lean) applies the adjoint identity before integration. Ground matrix elements are independent of the chiral displacements. With only the middle interval growing, [SlabSeparation](SlabSeparation.lean) gives

$$
\begin{aligned}
\lim_d\lim_t f_2(d,t)&=\xi,\\
\lim_{n\to\infty}\lim_d\lim_t f_4(n,d,t)
   &=\|S.\mathrm{cut}\,0\,v\|^2,\\
\|S.\mathrm{cut}\,0\,v\|^2-|\xi|^2
   &=\|S.\mathrm{cut}\,0\,v-\xi\Omega\|^2 .
\end{aligned}
$$

For nontrivial filters write $\exists^{\rm freq}$ for occurrence in every filter tail. By [LongTest](LongTest.lean) and [PairCriterion](PairCriterion.lean),

$$
\begin{aligned}
S.\mathrm{cut}\,0\,v=\xi\Omega
\quad\Longleftrightarrow\quad
&\forall\epsilon>0,\ \exists^{\rm freq} n,\
\exists^{\rm freq} d,\ \exists^{\rm freq} t,\\[-2pt]
&\operatorname{Re} f_4(n,d,t)-|f_2(d,t)|^2<\epsilon .
\end{aligned}
$$

The inner readings use the same cutoff. There is no finite-spacing sign assumption on the difference. Strong convergence of the heat operators needs no prior gap. The order of the three quantifiers matters.

For the specified displaced pair in [FixedSignal](FixedSignal.lean), a common positive lower bound on its modulus at nested frequent periods and cutoffs is equivalent to $\xi\ne0$.
[MagneticSelection](MagneticSelection.lean) alternatively obtains $\operatorname{Re}\xi>0$ from [BareMargin](BareMargin.lean) and convergence to zero of the AP massive-minus-massless pair at each sufficiently large fixed period. The one-sided comparison uses the full periodic numerator and its own positive vacuum denominator. Matching filter indices gives no identification of the two laws. Positivity of the real part alone leaves the imaginary part undetermined.

## 2. From common measurements to sectors

1. [Primary](Primary.lean) requires the physical variation and time Ward data, spacelike exchange, heat family and reachability, Poincaré action and the first chiral Ward reading with adjoint reflection. [Primary.prepare](AppliedSurvey.lean) builds the central measure and linked fields. [CommonTests](CommonTests.lean) takes a countable spanning catalogue and finite approximations to separating ground readings. Squared errors below $2^{-n}$ on the first $n$ labels give summability at each label. The [weak stress tests](PrimaryHistory.lean) and [CommonSurvey](CommonSurvey.lean) calibrate the same fields almost everywhere.
2. [PhysicalSchedule](PhysicalSchedule.lean) uses the unique simultaneous fit of [GaugeFit](GaugeFit.lean). [Running](Running/README.md) proves that the numerical schedule can meet the proposed trajectory requirements. [PhysicalFactors](PhysicalFactors.lean), [JetSmear](JetSmear.lean) and [JetAlphabet](JetAlphabet.lean) retain AP Wilson differences for the gluino, periodic clover differences, the physical spacing powers and one quadrature volume. A table is linear in the field label. The even mean is removed using its own normalized law and the prescribed scalar restored. Odd means vanish.
3. A permutation after real-time continuation cannot be justified by exchanging timelike letters on a fixed AP list. [OrderedSites](OrderedSites.lean) reassigns strictly ordered Euclidean positions. [LaplacePhase](LaplacePhase.lean), [ContinuedWords](ContinuedWords.lean) and [ScheduledWords](ScheduledWords.lean) continue the whole word. The signed finite tests keep the width, polynomial, grid, heat and clock limits in their stated order. [APSurface](APSurface.lean) proves equivalence with the common energy estimates under the ordered limits. [BundleSurface](BundleSurface.lean) transfers the signed gradient, current and primitive curl combinations to the linked fields.
4. [CommonLab](CommonLab.lean) carries the two-site Ward experiment, collision window, shell orders, stress moment, physical covariance, angular and equatorial equations on the common labels. [EmptyCalibration](EmptyCalibration.lean) compares one empty reading with the AP pair. [LabSurvey](LabSurvey.lean) applies the common experiment to the reconstructed fields. No new family of independently chosen sector experiments enters the theorem.

## 3. The conclusion and its limits

For the resulting probability measure $\nu$, [RegisteredGap](RegisteredPatch.lean) uses the point scalar of that same reconstructed field. Its square is $\xi$. Its sign can depend on the sector.
[Exhaustion](Exhaustion.lean) gives increasing measurable sets $A_n$ and thresholds $1/(n+1)$ with

$$
\nu\left(\bigcup_n A_n\right)=1,\qquad \lim_{n\to\infty}\nu(A_n)=1 .
$$

In a sector in $A_n$, write $d=1/(n+1)$ and $\Omega$ for its own vacuum.
[PhysicalSector](PhysicalSector.lean) proves the low projection and, for each supported energy-momentum $(p^0,\mathbf p)$, the alternatives

$$
S.\mathrm{cut}\,d\,x=\langle\Omega,x\rangle\Omega,\qquad
p^0\ge0,\qquad
p=0\quad\text{or}\quad (p^0)^2-\|\mathbf p\|^2\ge d^2 .
$$

The same sector has the closed charge graphs, a rank-four real evaluation on an odd state and the vacuum kernel of each nonzero Hermitian charge. This gives no uniform gap over the union.

The physical inputs still include the primary system, laws, spin registration, separating tests, stress calibration, scalar shell, common experiment and its measurement functions. The lattice side still needs the interacting generated fits, physical mixing tables, ordered limits, calibration, reflected bound, signed energy estimates and the nonzero comparison. One calibrated empty reading does not construct the other measurements. Neither the existence of the required interacting history nor the unconditional mass-gap statement follows here.

## 4. Reproduction and review

Use Lean 4.19.0, a full Git checkout containing the pinned commits, and the packages and built Mathlib of [the formal project](../../mass_gap_formal_20261227/). From the root run

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error "$p/verify.py" --stage /new/private/sector
python3 -I -B -W error "$p/Running/verify.py" --sources-only
python3 -I -B -W error "$p/Running/verify.py" --stage /new/private/running
~~~

Both checkers accept the same optional flags. Use `--project` for a separate checkout with the pinned package lock, `--mathlib-build` for the same source with a separate full build. Use `--resume` only for a trusted private stage from this checker with unchanged external builds, compiler and flags. A new directory forces a new build. The checks use one Lean thread, trust zero and fatal warnings. The accepted axiom set is `propext`, `Classical.choice` and `Quot.sound`.

A single file of over 11,000 report commands exhausted the Lean stack on macOS. Each replacement batch imports every root and checks up to 384 names, followed by an aggregate check. The parent covers 408 local modules with 1,862 reports and a total of 3,293 modules with 12,585 reports. The trajectory has its own closure of 157 modules with 993 reports. The latter overlaps the former. Counts describe coverage, not a scientific grade.

Signed internal AI reviews by OpenAI Codex GPT-6 /root/single_mark_review under Li Botao, same model family as the author, cover the [sector core](CORE_REVIEW.md), [survey](SURVEY_REVIEW.md), [finite tests](FINITE_REVIEW.md), [continuation](CONTINUATION_REVIEW.md), [selection](SELECTION_REVIEW.md) and [trajectory](RUNNING_REVIEW.md).
