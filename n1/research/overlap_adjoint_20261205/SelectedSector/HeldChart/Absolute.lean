import HeldChart.Payload
import InteriorJets.Array

/-! A uniform neighborhood for the compulsory product works for any measurable bounded word. Its bound may depend on the word. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators


open Guarded InteriorJets KernelJets MagneticGrid GroupedPaths
open Filter Topology MeasureTheory Matrix
variable {E ι χ J T Seed : Type} [Fintype ι] [Fintype χ] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {chart : Set (ι → ℝ)}
    (coord : J × χ ↪ ι) (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    {R d : ℝ} (pr : 0 < R) (lo : 1 < d) (hi : d < 2)
    {Q : Matrix ι ι ℝ} {β : ℂ} {Z : chart → E → ι → ℝ} {F b : chart → E → ℂ}
    (mz : ∀ w, Measurable (fun z => Z z w)) (mf : ∀ w, Measurable (fun z => F z w))
    (mb : ∀ w, Measurable (fun z => b z w))
    (v : Fin 0 → E)

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
include pr lo hi in
theorem piece (Z₀ : E → ι → ℝ) (f : E → ℂ) (p : picks g) (w : E) :
    ‖split coord blocked g R d Z₀ f p w‖ ≤ ‖f w‖ := by
  let main := fun j u => radial coord (2*R) (8*R) j (Z₀ u)
  let rare := fun j u => radial coord R (d*R) j (Z₀ u)
  have e := Guarded.isometry blocked g main rare w (fun _ => radial_range coord _ _)
    (fun _ => radial_range coord _ _) (fun j => Guarded.inside coord j _ pr
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right lo pr)
      (mul_lt_mul_of_pos_right hi pr)) (f w)
  exact (Finset.single_le_sum (s := Finset.univ) (f := fun q =>
    ‖part blocked g main rare w (f w) q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)).trans_eq e

include pr lo hi mz mf mb in
theorem bounded (dom : MeasurableSet chart) (w : E) {B : ℝ}
    (h : ∀ z, ‖b z w‖ ≤ B) (ok : Integrable (reading Q β F w v)) (p : picks g) :
    Integrable (reading Q β (fun z =>
      split coord blocked g R d (Z z) (fun a => F z a * b z a) p) w v) := by
  classical
  have m := split_measured coord blocked g Z mz
    (fun _ : Unit => fun z a => F z a * b z a) (fun _ a => (mf a).mul (mb a)) p () w R d
  refine (ok.norm.mul_const B).mono' ?_ ?_
  · unfold reading
    simp only [iteratedFDeriv_zero_apply]
    exact ((density_measured Q β).mul (measurable_clip dom _ () m)).aestronglyMeasurable
  filter_upwards with z
  by_cases hz : z ∈ chart
  · let x : chart := ⟨z,hz⟩
    simp only [reading,clipped,dif_pos hz,iteratedFDeriv_zero_apply,norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (piece coord blocked g pr lo hi (Z x) (fun a => F x a * b x a) p w).trans
      ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)))
  simp [reading,clipped,hz]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.piece
#print axioms XuGap.HeldChart.bounded
