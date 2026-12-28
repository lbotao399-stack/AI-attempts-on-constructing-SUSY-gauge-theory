# Native short-test approximation and decay of the original point compression

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [H1 and U1 diagnostics](../mass_gap_h1_u1_progress_20261228/SCORE.md) · [Verified source list](sources.json) · [Replay](REPLAY.md)

Shaoyang Guo (guoshaoyang-pku) operated GPT-6.3 Astra for the derivation, Lean proofs and replay on 28 December 2026. This is a conditional analysis of the native continuum argument in Kai Xu, [arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2), Appendix D. It uses the finite-band ultralimit of the [native cone-density work](../mass_gap_h1_native_cone_density_20261228/README.md). There is no change to the regulator, physical source family, grading or score.

## From one physical field to ordinary small energies

Take a single `ContinuumSector` $X$ and a nonempty finite family of its field labels $a_j$. Let $A_j(E)$ denote the physical point form at the origin compressed on both sides to the closed energy band $[0,E]$. With the hypotheses below, [`tail_tensor`](SquareTensor.lean#L52) proves that for every $\delta>0$ and every sufficiently small positive $E$,
$$
    \max_j\|A_j(E)\|\le \delta E^5 .
$$
The threshold applies to every component at once. None of the labels needs to be self-adjoint.

* For each component assume [`FifthBound`](FieldPair.lean#L26), a bound $\|A_j(E)\|\le C_j E^5$ near zero.
* Assume the original compact-test `WardLocality` and [conjugate vacuum decay](CanonicalAverage.lean#L22) $\|A_j(E)^*\Omega\|=o(E^5)$. This is a hypothesis on one vector per label.
* Use one [equal-cutoff bound](SquareTensor.lean#L31) on the original smear for each label. Put $e_i=2^{-i}$ and $f_i(x)=e_i^{-1} f(e_i x)$. For every Schwartz test $f$ with closed support inside the open unit diamond, require a constant $A_f\ge0$ such that for each positive integer $n$ and all sufficiently large $i$,
$$
  \left\|P_{e_i n}\,\operatorname{smear}(a_j,f_i)\,P_{e_i n}\right\|\le A_f(1+n).
$$
The threshold in $i$ may depend on $f$, the label and $n$. The same $A_f$ works for every $n$ at a given label. This bound is a separate physical input. Polynomial growth of the point field alone gives no such step in this argument.

[`square_tensor`](SquareTensor.lean#L46) also accepts a weaker selection condition. For each strictly increasing sequence of dyadic indices one may choose a single ultrafilter containing the tails of the index set. It must work for all the tests and integers for this label. The displayed bound then need only hold on a member of that ultrafilter, which may vary with $f,n$. [`regular_tensor`](RegularTensor.lean#L33) remains available with a direct bound on the two native rows.

### From one square to both rows

[PhysicalSquares](PhysicalSquares.lean#L26) identifies the displayed measurement with the sampled square on that band. Nesting recovers all rectangular compressions inside it. For a window with index $j>0$ the projection is $P_{e_i(j+2)}-P_{e_i j}$. At $j=0$ it is the entire $P_{2e_i}$, including the zero-energy subspace.

Let $B_{jk}(f)$ be the resulting rectangle between windows $j,k$ at a fixed scale. [ScreenOrder](ScreenOrder.lean#L22) integrates the actual time translation by parts and obtains
$$
  (1+|j-k|)\|B_{jk}(f)\|\le
    3\|B_{jk}(f)\|+2\|B_{jk}(\tfrac12\partial_0 f)\|.
$$
The derivative has the same support bound. Iteration in [LinearWindows](LinearWindows.lean#L21) gives a numerator linear in $1+j+k$ and any inverse power of $1+|j-k|$. Exponent three suffices for the existing row and column summation. At every finite step only finitely many sets of indices need to be intersected.

[ScaledClock](ScaledClock.lean#L19) and [RectangleTime](RectangleTime.lean#L20) identify the actual energy commutator on both band edges. [SquarePair](SquarePair.lean#L35) takes the adjoint of the same sampled square at the conjugate test and reverses the two cutoffs. Consequently [SquareRegular](SquareRegular.lean#L20) supplies both order-one bounds and their iterated time commutators on the native smooth domain. No separate physical inequality is required for the conjugate label.

### Constructing the local measurements

For a test $f$ in the diamond, take the actual field at $e_i^{-1}f(e_i x)$ and its original backward action. [PhysicalParity](PhysicalParity.lean) derives the parity of both native rows from the original grading. [LocalRows](LocalRows.lean) places their translates in the original ball centered at $y/e_i$ of radius $\eta/e_i$. The compact Ward identity supplies the charge variation in the opposite parity. The conjugate row uses the conjugate test at the original conjugate label.

[ShiftWindows](ShiftWindows.lean) and [NativeShift](NativeShift.lean) transport these translates through the original cutoff windows. [SpinRows](SpinRows.lean) handles the factor $1/\sqrt{e_i}$ in the charge variation. [PhysicalLocality](PhysicalLocality.lean) then proves the signed locality identities on the same native core for the two actions and their actual spin variation.

[LocalOrbit](LocalOrbit.lean) assembles these identities, the adjoint pairing, the native D3 data and the two regularity bounds. One seed with radii $1/32$ and $1/16$ and its slope cost work for every test and every smoothing parameter. This constructs all readings needed in [the preceding theorem](NativeTensor.lean#L39). The preceding theorem remains available for a direct measurement argument.

### Where the square average and charge data come from

[DualPower](DualPower.lean) proves the conjugate identity for every finite band and point. The adjoint norm identity gives one low-energy constant for both labels. [CanonicalRead](CanonicalRead.lean) identifies the forward action with that in [#1196](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1196) by the equality $E^{-1} f(Ex)=E^{-5} E^4 f(Ex)$ in the physical sampling integral. Pairing with all smooth vectors identifies the two backward actions on the same domain. We need no comparison of self-adjoint extensions.

[CanonicalAverage](CanonicalAverage.lean#L26) uses that backward action to transfer the positive square average on input band two from [the physical source theorem](../mass_gap_h1_physical_point_global_20261228/ActualOriginalLocalPairFromPhysicalPoint.lean). The graph in the reading still comes from the original pair. [NativeReadings](NativeReadings.lean#L30) uses the [native D3 contract](../mass_gap_h1_actual_native_d3_20261228/ActualNativeD3Contract.lean) from [#1204](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1204) on the very same ultrafilter. It supplies the Ward core, grading and energy cutoff and fixes the real part of the standard positive profile. This constructs [the data used by the earlier theorem](DyadicSector.lean#L67).

### From the selected limit to the full energy interval

[Rectangles](Rectangles.lean#L23) uses the actual left and right bands $e_i l,e_i m$ and scales the point form by $e_i^{-5}$. [FifthTest](FifthTest.lean) uses $f_E(x)=E^{-1}f(Ex)$. Changing variables in four dimensions supplies the other four inverse powers. [PhysicalRead](PhysicalRead.lean) identifies the resulting rectangular integral using the sampling law. [FieldPair](FieldPair.lean) takes the action and the adjoint from the same smearing on the smooth domain. Thus [`physical_decay`](PhysicalDecay.lean#L64) proves convergence of $\|A_j(e_i)\|/e_i^5$ to zero along this ultrafilter.

If convergence on the full dyadic sequence failed, there would be a strictly increasing selection on which the ratio stayed above some positive number everywhere. No ultrafilter on that selection could give zero. [DyadicLimit](DyadicLimit.lean) then places $E$ below a dyadic scale $d$ with $d\le 2E$. Nesting gives $\|A_j(E)\|\le\|A_j(d)\|$ and the denominator costs at most $2^5$. An alternative lemma accepts all cofinal ultrafilters on the original dyadic sequence.

The fifth-power argument remains conditional on the original field estimates, Ward locality and the stated order-one estimate on the physical smears. The normalization here is the one for a fifth-power point bound in [Xu, Appendix D.3](https://arxiv.org/html/2612.20720v2#A4.SS3). The [odd curl argument](../mass_gap_20261227/gap_curl_locality_dec27.md) uses a different exponent $9/2$. It does not supply a microscopic continuum sector or establish H1.

## The two underlying transfer arguments

For a sequence $e_i>0$, write $P_b$ for the **closed** energy cutoff of one joint spectrum and $U$ for the given ultrafilter on the natural numbers. With the global and local data described below, [`XuGap.NativeSchwartz.original_decay`](PointZero.lean#L85) proves

$$
  \lim_{i\to U}\left\|P_{e_i}\,D_{11i}\,P_{e_i}\right\|=0.
$$

This is a statement about the original operator norms. It applies to the supplied array, with its normalization. The theorem does not assert that an arbitrary family of interacting fields satisfies the hypotheses. It gives convergence along the specified ultrafilter. The dyadic argument above gives one sufficient family of selections for the physical fifth-power normalization.

### The two inputs that should be kept separate

1. **Global test data.** For every Schwartz test $f$, provide [`NativeCutBlocks`](../mass_gap_h1_native_field_energy_20261228/ActualFiniteBandUltralimitNativeCutBlocks.lean) for the same spectrum and scales. At fixed input cut, the output tails are uniformly Cauchy in operator norm over $i$. Bounds and tail thresholds can depend on $f$. In [`Tested`](BlockRead.lean), every one of these blocks is the integral
   $$
   B_f(l,m,i)=\int f(x)\,W_{e_i l}(x/e_i)\,D_{lmi}\,W_{e_i m}(-x/e_i)\,dx ,
   \qquad W_b(y)=S.U(\mathrm{splitPosition}(y))P_b .
   $$
   The same array $D$ works for every $f$. The proof here puts no common norm bound on that array.
2. **Local fields.** [`LocalSource`](PointZero.lean#L36) applies only to tests supported in the open diamond of radius $0<\eta\le 1$. It requires an [original local pair](../mass_gap_h1_native_witness_density_20261228/ActualOriginalLocalPair.lean) matching $B_f(l,2,i)$ for every $l,i$ before the limit. It also requires the positive square average on the adjoint column and the local measurement orbit for each positive smoothing parameter. The local pair includes both row estimates, the adjoint relation, cut bounds and tails. The theorem also uses the stated Ward core, energy cut, grading, short seed and positive normalized profile.

In particular one can use a bounded column for a general test without constructing its full unbounded field. The approximating local fields still carry the graph and physical average hypotheses. The [D1, D4 and D5](../mass_gap_h1_u1_progress_20261228/SCORE.md) tasks of supplying these inputs for the theory remain distinct.

## Starting with untested rectangles

[`raw_decay`](RawDecay.lean#L55) proves $\lim_{i\to U}\|D_{11i}\|=0$. It accepts a different set of initial data. The [untested array](RawBlocks.lean) must restrict on both sides under the actual cuts, and satisfy a common bound
$$
    \|D_{lmi}\|\le C(1+l+m)^p .
$$
In particular $P_{e_i}D_{11i}P_{e_i}=D_{11i}$. The price of this route is a common polynomial bound and, for a local test, identification of the forward field on **all** finite rectangles. The [short-test hypotheses](RawDecay.lean#L36) still require actions on the common smooth domain with an adjoint pairing, the source average and the measurement orbit. The last two are for the graph and column constructed from those very actions. The spectrum, scale sequence, Ward data and profile are unchanged.

* [Screen](Screen.lean) uses $P_{2e_i}$ at $j=0$ and $P_{(j+2)e_i}-P_{je_i}$ for $j>0$. This keeps the zero-energy subspace. The windows overlap. [ScreenMotion](ScreenMotion.lean) divides the time generator by $2e_i$ to obtain unit-width intervals beginning at $j/2$. The two differentiated waves give opposite signs.
* [RapidWave](RapidWave.lean) and [RapidRows](RapidRows.lean) give, for every integer $N\ge 0$, a bound on the four-term difference of tested blocks by $C_N(f)(1+j+k)^p/(1+|j-k|)^N$. The constant works for every scale. [MirrorTest](MirrorTest.lean) interchanges the original cuts, takes the Hilbert adjoint of the array and conjugates the position test. [FiniteRead](FiniteRead.lean) uses the common-domain pairing to identify the adjoint without a second field identification.
* At fixed input $m$, [ColumnDecay](ColumnDecay.lean) uses $N=p+2$ and an induction in $m$ to control each consecutive output increment by $M_m(f)/(1+j)^2$. [TestedBlocks](TestedBlocks.lean) supplies the global uniform Cauchy tail. [ColumnLimit](ColumnLimit.lean#L58) telescopes the increments, then tests under arbitrary integer output cuts tending strongly to the identity. The actual uncut column has error at most $2M_m(f)/(1+n)$ in operator norm. [RawPair](RawPair.lean#L48) constructs the original pair with these bounds for both actions.

## Proof of the common conclusion

1. **Continuity without a supplied uniform seminorm.** [BlockRead](BlockRead.lean) integrates against a fixed bounded continuous orbit at each triple of indices. For one test and a fixed input cutoff, nesting controls all small output cutoffs by a single finite one. The uniform Cauchy tail controls the rest. [TestSeries](TestSeries.lean) proves convergence of normally summable Schwartz series, including every polynomial weight and derivative. [TestComplete](TestComplete.lean) extracts a rapidly Cauchy subsequence and proves completeness and barrelledness. Uniform boundedness in [ColumnBound](ColumnBound.lean#L42) now supplies one continuous seminorm controlling the whole column for **all** tests.
2. **The signs and the factor two.** [FutureMesh](FutureMesh.lean) chooses tags on the actual future cone, including its boundary. The input cutoff in the column is $2e_i$. After halving both frequencies the negative input has energy magnitude at most one, while the positive output can be arbitrarily energetic. With Mathlib's Fourier convention the forbidden-support condition is evaluated at $-k/(2\pi)$ for a transfer $k$ satisfying $\|k_\perp\|\le k_0+2$. [Transfer](Transfer.lean) changes variables once in dimension four. The map $h(x)\mapsto h(2x)$ is onto and takes a short test of radius $2\eta$ to one of radius $\eta$ by [Rescale](Rescale.lean). This is where the auxiliary input of radius two enters.
3. **Approximation for one vector.** [Density](Density.lean) applies the existing [cone density theorem](../mass_gap_formal_20261227/LocalBounds/Cone.lean) to the continuous column map. [ShortTransfer](ShortTransfer.lean) gives, for each input vector and accuracy, a test supported in the desired diamond. The approximation is in Hilbert norm with the full output retained. The test may depend on the vector. There is no uniform operator-norm density claim.
4. **Return to the original norm.** [ColumnMatch](ColumnMatch.lean) uses equality at finite output cutoffs and uniqueness of the column limit to match a local graph on the true input band. The [original point argument](../mass_gap_h1_actual_d4_read_20261228/ActualOriginalPointZero.lean) then gives [`low_zero`](PointZero.lean#L50) for every global test. A single Fourier plateau, valid for every $e_i>0$, recovers the exact compressed operator at $l=m=1$. A positive norm lower bound along $U$ would produce [witness vectors](../mass_gap_h1_native_cone_density_20261228/ActualNativeWitnessChoice.lean) and a [nonzero true-cut readout](../mass_gap_h1_native_witness_density_20261228/ActualNativePointWitness.lean), contradicting `low_zero`.

The plateau and the vanishing readout use the same spectrum and cutoff. This last step is needed because vanishing matrix elements on a fixed list of vectors alone would not imply vanishing operator norms.
