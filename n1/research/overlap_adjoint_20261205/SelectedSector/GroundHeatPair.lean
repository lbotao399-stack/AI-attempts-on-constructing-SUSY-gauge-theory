import SelectedSector.RemotePair

/-! A chiral pair at one positive heat width has exactly the
ground component of any two unit-mass compact smears. The left
vector is arbitrary in the entire ground space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1800000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}

theorem Primary.hot_ground (hc : Chiral R.fields i) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (f g : OriginalRealCompactTest) (u : S.resolution.smooth) (hu : S.cut 0 u = u) :
    ⟪(u:H),hot (R.M i) t f.val (originalU06HeatOp851 S r (hot (R.M i) t g.val R.Ω))⟫_ℂ =
    ⟪(u:H),ordered R.fields i f g⟫_ℂ := by
  let X := R.fields.smear i f.val
  let A := originalWordHeatMap851 S ht
  have e (v : H) : ⟪(u:H),hot (R.M i) t f.val v⟫_ℂ = ⟪(X.back u:H),(A v:H)⟫_ℂ := by
    rw [hot_eq _ ht]
    change ⟪(u:H),S.read (originalWordHeatSymbol851 t) (X.act (A v))⟫_ℂ = _
    rw [←originalU06Heat_self851 ht.le]
    change ⟪(originalU06HeatOp851 S t u:H),(X.act (A v):H)⟫_ℂ = _
    rw [heat_fixed hu ht.le]
    exact (X.reverse.formal u (A v)).symm
  rw [e,hot_eq _ ht,R.heat_rest]
  have h := (hc f).heated R.generator (hc g) hu R.ground (add_nonneg ht.le (add_nonneg hr ht.le))
  rw [originalU06HeatOp_add851 S ht.le (add_nonneg hr ht.le),
    originalU06HeatOp_add851 S hr ht.le] at h
  exact h

theorem Primary.two_ground (hc : Chiral R.fields i) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (x y : Momentum)
    {a : OriginalRealCompactTest} (ha : (∫ x, a.val x) = 1) :
    S.cut 0 (S.transport x ((R.M i).matrix t) (originalU06HeatOp851 S r
      (S.transport y ((R.M i).matrix t) R.Ω))) =
      S.cut 0 (ordered R.fields i a a) := by
  let M := R.M i
  apply ext_inner_left ℂ
  intro z
  let u := (S.input 0).includeBand z
  have hu : S.cut 0 u = u := (S.cut_band 0).idem z
  let E := originalU06HeatOp851 S r
  let A := S.transport x (M.matrix t)
  rw [←(S.cut_band 0).hermitian,←(S.cut_band 0).hermitian]
  have e (f g : OriginalRealCompactTest) (hf : (∫ z, f.val z) = 1) (hg : (∫ z, g.val z) = 1) :
      ⟪(u:H),hot M t f.val (E (hot M t g.val R.Ω))⟫_ℂ = ⟪(u:H),ordered R.fields i a a⟫_ℂ := by
    unfold E
    rw [R.hot_ground hc ht hr f g u hu,←hu,(S.cut_band 0).hermitian,(S.cut_band 0).hermitian,
      hc.square (R.generator 0) R.ground R.translates a f g ha hf hg,
      hc.square (R.generator 0) R.ground R.translates a a a ha ha ha]
  have l (g : OriginalRealCompactTest) (hg : (∫ z, g.val z) = 1) :
      ⟪(u:H),A (E (hot M t g.val R.Ω))⟫_ℂ = ⟪(u:H),ordered R.fields i a a⟫_ℂ := by
    apply tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜:=ℂ) (hot_position M t x _))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (e _ g (probe_mass _ _) hg).symm)
  apply tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜:=ℂ)
    ((A.continuous.tendsto _).comp ((E.continuous.tendsto _).comp (hot_position M t y R.Ω))))
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (l _ (probe_mass _ _)).symm)

theorem Primary.ground_pair (hc : Chiral R.fields i) {t : ℝ} (ht : 0 < t)
    {a : OriginalRealCompactTest} (ha : (∫ x, a.val x) = 1) :
    S.cut 0 ((R.M i).matrix t ((R.M i).matrix t R.Ω)) =
      S.cut 0 (ordered R.fields i a a) := by
  simpa only [JointSpectrum.transport_zero,originalU06HeatOp_zero851,ContinuousLinearMap.one_apply]
    using R.two_ground hc ht (le_refl 0) 0 0 ha

#print axioms XuGap.SelectedSector.Primary.hot_ground
#print axioms XuGap.SelectedSector.Primary.two_ground
#print axioms XuGap.SelectedSector.Primary.ground_pair
end XuGap.SelectedSector
