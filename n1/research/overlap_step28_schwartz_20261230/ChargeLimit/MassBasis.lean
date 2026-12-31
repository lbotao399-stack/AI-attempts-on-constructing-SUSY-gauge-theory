import ChargeLimit.MassWord
import ChargeLimit.MinorHadamard

/-! Pull the bound through the unitary substitution of the
Gram-Schmidt basis. Neither a determinant phase nor a dimension
factor appears in the resulting estimate. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact

theorem blade_bound {t b : ℝ} (ht : 0 < t) (hl : t ≤ 1) (hb : 0 ≤ b)
    {A : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) (hw : weight (t^2) A ≤ b^4)
    (B : Frame N) (l : List (Component N)) :
    t ^ l.length * ‖value A (blade B l)‖ ≤ b := by
  let U := unit B
  have hu : U * star U = 1 := unit_orthogonal B
  have hR : star (star U) * star U = 1 := by rwa [star_star]
  have hR' : star U * star (star U) = 1 := by
    rw [star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hu)
  obtain ⟨ha',h'⟩ := pullback ha h hR hR'
  have hl' : t^2 ≤ 1 := by nlinarith
  have h1 := left (sq_nonneg t) hl' (norm_of_unitary (unit_transpose hR')).le A
  have h2 := right (sq_pos_of_pos ht) hl' (norm_of_unitary hR).le ((star U)ᵀ * A)
  have he := berezin_subst (star U) (gaussianOn A * Paper.subst U (word l))
  rw [map_mul,gaussian_subst,Paper.subst_comp,hu,Paper.subst_one] at he
  have hv := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hb
    ((word_weight ht hl l ha' h').trans (h2.trans (h1.trans hw)))
  change _ * ‖berezinOn (gaussianOn _ * word l) / massIntegral N‖ ≤ b at hv
  rw [he,mul_div_assoc,norm_mul,unit_det hR,one_mul] at hv
  exact hv

end ChargeLimit.MassBound
