import SeaMeasured.Envelope

/-! Restoring the physical scaling of the two centered source rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable {t H : ℝ} (hu : t ≤ 1)
variable (f : ℝ → ℂ) (n : ℕ) (q : ℕ → ℝ) (ord : Monotone q)
variable (start : 0 ≤ q 0) (stop : q n ≤ t)
def scaledAt (m : ℝ) := ((1-m : ℝ):ℂ) * f m

theorem scaled_size (hu : t ≤ 1) (hf : ∀ x ∈ Set.Icc 0 t, ‖f x‖ ≤ H)
    {x : ℝ} (hx : x ∈ Set.Icc 0 t) : ‖scaledAt f x‖ ≤ H := by
  rw [scaledAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (hx.2.trans hu))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hx.1)).trans (hf _ hx)

include hu ord start stop in
theorem scaled_var (hf : ∀ x ∈ Set.Icc 0 t, ‖f x‖ ≤ H) :
    length (scaledAt f) n q ≤ length f n q + t*H := by
  have b := ord (Nat.zero_le n)
  have hp := (norm_nonneg _).trans (hf _ ⟨start,b.trans stop⟩)
  have e (k : ℕ) (hk : k ∈ Finset.range n) :
      ‖scaledAt f (q (k+1)) - scaledAt f (q k)‖ ≤
        ‖f (q (k+1)) - f (q k)‖ + (q (k+1) - q k)*H := by
    have a := start.trans (ord (Nat.zero_le k))
    have m := ord (Nat.le_succ k)
    have d := (ord (show k+1 ≤ n from Finset.mem_range.mp hk)).trans stop
    apply (one_step (sub_nonneg.mpr (m.trans (d.trans hu))) (sub_le_sub_left m 1)
      (sub_le_self _ a) (f (q k)) (f (q (k+1)))).trans
    rw [show 1-q k-(1-q (k+1)) = q (k+1)-q k by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf _ ⟨a.trans m,d⟩) (sub_nonneg.mpr m))
  apply (Finset.sum_le_sum e).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_range_sub]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((sub_le_self _ start).trans stop) hp)

#print axioms XuGap.SeaMeasured.scaledAt
#print axioms XuGap.SeaMeasured.scaled_size
#print axioms XuGap.SeaMeasured.scaled_var

end XuGap.SeaMeasured
