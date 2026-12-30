import SelectedSector.Average
import SelectedSector.Corner

/-! An original spatial pair at nonzero separation, evaluated on one
common ground test. The order is minus site then plus site. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

structure Sites where
  v : Spatial
  unit : ‖v‖ = 1
  r : ℕ → ℝ
  positive : ∀ n, 0 < r n
  small : Tendsto r atTop (𝓝 0)

variable (X : Sites)

def Sites.first (n k : ℕ) : OriginalRealCompactTest :=
  probe (spaceVector ((-X.r n/2) • X.v)) (narrow (X.positive n) k)

def Sites.second (n k : ℕ) : OriginalRealCompactTest :=
  probe (spaceVector ((X.r n/2) • X.v)) (narrow (X.positive n) k)

theorem Sites.apart (n k : ℕ) :
    XuGap.apart (tsupport (X.first n k).val) (tsupport (X.second n k).val) :=
  spacelike X.v X.unit (X.positive n) k

/-- K n is the actual ordered matrix element in the two displacement
variables about the literal sites. Outside the spacelike chart its
measurable extension may be chosen arbitrarily. -/
structure PointPair (F : ContinuumFields S.resolution ι) (i : ι) (u : H) (X : Sites) where
  K : ℕ → Momentum × Momentum → ℂ
  measurable : ∀ n, AEStronglyMeasurable (K n) (volume.prod volume)
  continuous : ∀ n, ContinuousAt (K n) 0
  sample : ∀ n, ∀ᶠ k in atTop,
    XuGap.apart (tsupport (X.first n k).val) (tsupport (X.second n k).val) →
    ⟪u,ordered F i (X.first n k) (X.second n k)⟫_ℂ =
      ∫ z, density (narrow (X.positive n) k) z • K n z ∂volume.prod volume

variable {X} {i : ι} {u : H} (P : PointPair F i u X)

theorem PointPair.literal (n : ℕ) :
    Tendsto (fun k => ⟪u,ordered F i (X.first n k) (X.second n k)⟫_ℂ)
      atTop (𝓝 (P.K n 0)) := by
  apply (pair_average (X.positive n) _ (P.measurable n) (P.continuous n)).congr'
  filter_upwards [P.sample n] with k hk
  exact (hk (X.apart n k)).symm

theorem PointPair.center (C : Common S F Λ) (h : Chiral F i)
    (a : OriginalRealCompactTest) (ha : (∫ x, a.val x) = 1) (hu : S.cut 0 u = u) (n : ℕ) :
    P.K n 0 = ⟪u,S.cut 0 (ordered F i a a)⟫_ℂ := by
  apply tendsto_nhds_unique (P.literal n)
  apply tendsto_const_nhds.congr'
  filter_upwards with k
  have hw : S.cut 0 (ordered F i (X.first n k) (X.second n k)) =
      S.cut 0 (ordered F i a a) :=
    (h.square C.generator C.ground C.move a _ _ ha (probe_mass _ _) (probe_mass _ _)).trans
      (h.square C.generator C.ground C.move a a a ha ha ha).symm
  rw [←hw,←(S.cut_band 0).hermitian,hu]

#print axioms XuGap.SelectedSector.Sites
#print axioms XuGap.SelectedSector.Sites.first
#print axioms XuGap.SelectedSector.Sites.second
#print axioms XuGap.SelectedSector.Sites.apart
#print axioms XuGap.SelectedSector.PointPair
#print axioms XuGap.SelectedSector.PointPair.literal
#print axioms XuGap.SelectedSector.PointPair.center
end XuGap.SelectedSector
