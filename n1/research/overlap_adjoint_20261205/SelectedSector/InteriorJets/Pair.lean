import InteriorJets.FixedRate
import Guarded.Plateaus

/-! The two real profiles have derivative rates uniform in all other blocks. Their radii are fixed multiples of the same R. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff

theorem paired (χ : Type) [Fintype χ] (K : ℕ) {d : ℝ} (lo : 1 < d) :
    ∃ H : ℝ, 1 ≤ H ∧
    ∀ {ι E J : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (coord : J × χ ↪ ι) {R D : ℝ}, 0 < R → 0 ≤ D →
      ∀ (Z : E → ι → ℝ) (x : E), ContDiff ℝ K Z →
        (∀ k : ℕ, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Z x‖ ≤ R * D^k) →
        ∀ j k, k ≤ K →
          ‖iteratedFDeriv ℝ k (fun y => radial coord (2*R) (8*R) j (Z y)) x‖ ≤ (H*D)^k ∧
          ‖iteratedFDeriv ℝ k (fun y => radial coord R (d*R) j (Z y)) x‖ ≤ (H*D)^k := by
  obtain ⟨c,hc,h⟩ := uniform χ K (a := 2) (b := 8) (by norm_num)
  obtain ⟨b,hb,e⟩ := uniform χ K (a := 1) (b := d) (by nlinarith)
  refine ⟨max c b,hc.trans (le_max_left _ _),?_⟩
  intro ι E J _ _ _ coord R D pos hd Z x dz hz j k hk
  have r := e coord j pos hd Z x dz hz k hk
  rw [one_mul] at r
  exact ⟨(h coord j pos hd Z x dz hz k hk).trans
      (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) hd)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hd) _),
    r.trans (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hb) hd)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) _)⟩

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.paired
