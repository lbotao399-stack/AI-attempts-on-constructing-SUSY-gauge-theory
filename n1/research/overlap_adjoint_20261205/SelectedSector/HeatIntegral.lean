import SelectedSector.RapidHeat
import XuGap.OriginalU11PointHeatWard851

/-! Smear the original bounded heat matrix directly. The result
is exactly the two-sided heat regularization of the physical field,
also on inputs with no finite-energy assumption. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}

def hot (M : OriginalU06HeatFamily851 S) (t : ℝ) (f : SpaceTest) (v : H) : H :=
  ∫ x, f x • S.transport x (M.matrix t) v

variable (M : OriginalU06HeatFamily851 S)

theorem hot_integrable (t : ℝ) (f : SpaceTest) (v : H) :
    Integrable (fun x => f x • S.transport x (M.matrix t) v) := by
  refine (f.integrable.norm.mul_const (‖M.matrix t‖*‖v‖)).mono'
    (f.continuous.smul (S.transport_cont _ _)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    ((S.transport x _).le_of_opNorm_le (S.transport_bound x _) _) (norm_nonneg _)

variable [CompleteSpace H]

theorem hot_eq {t : ℝ} (ht : 0 < t) (f : SpaceTest) (v : H) :
    hot M t f v = (originalWordHeatMap851 S ht
      (originalU06ActualSmear851 M f (originalWordHeatMap851 S ht v)):H) := by
  apply ext_inner_left ℂ
  intro u
  let A := originalWordHeatMap851 S ht
  change ⟪u,∫ x, f x • S.transport x (M.matrix t) v⟫_ℂ =
    ⟪u,S.read (originalWordHeatSymbol851 t) (originalU06ActualSmear851 M f (A v))⟫_ℂ
  rw [←integral_inner (hot_integrable M t f v),←originalU06Heat_self851 ht.le]
  change _ = ⟪(A u:H),(originalU06ActualSmear851 M f (A v):H)⟫_ℂ
  rw [originalU06ActualSmear_sample851]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪u,f x • S.move x (M.matrix t (S.move (-x) v))⟫_ℂ =
    f x * originalU06Read851 M x (A u) (A v)
  rw [inner_smul_right,originalU11PointRead_heat851 S M x ht,S.move_inner,neg_neg]

theorem hot_rapid {a : ℕ → S.resolution.smooth} {x : S.resolution.smooth}
    (h : Rapid S a x) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (f : SpaceTest) :
    ∃ y : ℕ → S.resolution.smooth,
      (∀ n, hot M (originalWordHeatTime851 (k n)) f (a n) = (y n:H)) ∧
      Rapid S y (originalU06ActualSmear851 M f x) :=
  ⟨_,fun n => hot_eq M (originalWordHeatTime_pos851 (k n)) f (a n),
    ((h.heat hk).map (originalU06ActualSmear_regular851 M f)).heat hk⟩

#print axioms XuGap.SelectedSector.hot
#print axioms XuGap.SelectedSector.hot_integrable
#print axioms XuGap.SelectedSector.hot_eq
#print axioms XuGap.SelectedSector.hot_rapid
end XuGap.SelectedSector
