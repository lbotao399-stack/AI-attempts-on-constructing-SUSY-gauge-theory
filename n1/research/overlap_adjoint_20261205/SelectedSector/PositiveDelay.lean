import SelectedSector.OrderedSites
import XuGap.OriginalU06RationalHeatFamily851

/-! Strong continuity of positive heat translations on the whole
Hilbert space. The extension by clipping is used only outside the
small Euclidean test supports. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

def delay (t : ℝ) := originalU06HeatOp851 S (max t 0)

theorem delay.norm (t : ℝ) : ‖delay S t‖ ≤ 1 :=
  originalU06HeatOp_norm851 S (le_max_right _ _)

theorem delay.strong (v : H) : Continuous (fun t => delay S t v) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine S.strong (fun s => originalWordHeatSymbol851 (max s 0))
    (originalWordHeatSymbol851 (max t 0))
    (fun s => originalWordHeatBounded851 (le_max_right _ _))
    (originalWordHeatBounded851 (le_max_right _ _)) (K:=2) ?_ ?_ v
  · intro i p
    exact (norm_sub_le _ _).trans ((add_le_add
      (originalWordHeatUnit851 (le_max_right i 0) p)
      (originalWordHeatUnit851 (le_max_right t 0) p)).trans_eq (by norm_num))
  · intro p
    exact (show Continuous (fun s => originalWordHeatSymbol851 (max s 0) p)
      by unfold originalWordHeatSymbol851; fun_prop).tendsto _

theorem delay.cont {α : Type*} [TopologicalSpace α]
    {t : α → ℝ} {f : α → H} (ht : Continuous t) (hf : Continuous f) :
    Continuous (fun x => delay S (t x) (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto x)
  have v := tendsto_iff_norm_sub_tendsto_zero.mp (((delay.strong S (f x)).comp ht).tendsto x)
  have k := h.add v
  rw [zero_add] at k
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) k
  refine (norm_sub_le_norm_sub_add_norm_sub _ (delay S (t y) (f x)) _).trans ?_
  rw [←map_sub]
  exact add_le_add (((delay S _).le_of_opNorm_le (delay.norm S _) _).trans_eq (one_mul _)) le_rfl

theorem heat_transport (x : Momentum) (M : OriginalU06HeatFamily851 S)
    {t : ℝ} (ht : 0 < t) :
    originalU06HeatOp851 S (t/2) * S.transport x (M.matrix (t/2)) *
      originalU06HeatOp851 S (t/2) = S.transport x (M.matrix t) := by
  have e : M.matrix t = originalU06HeatOp851 S (t/2) * M.matrix (t/2) *
      originalU06HeatOp851 S (t/2) :=
    (congrArg M.matrix (add_halves t).symm).trans
      (M.compatibility _ _ (half_pos ht) (half_pos ht).le)
  rw [e,S.transport_apply,S.transport_apply]
  have h (y) : Commute (originalU06HeatOp851 S (t/2)) (S.move y) :=
    actualSpectralRead_commMove S (originalWordHeatBounded851 (half_pos ht).le) y
  simp only [← mul_assoc]
  rw [(h x).eq,mul_assoc _ (S.move (-x)),(h (-x)).symm.eq]
  simp only [mul_assoc]

#print axioms XuGap.SelectedSector.delay
#print axioms XuGap.SelectedSector.delay.norm
#print axioms XuGap.SelectedSector.delay.strong
#print axioms XuGap.SelectedSector.delay.cont
#print axioms XuGap.SelectedSector.heat_transport
end XuGap.SelectedSector
