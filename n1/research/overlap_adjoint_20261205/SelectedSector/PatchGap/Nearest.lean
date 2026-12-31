import PatchGap.Quaternion

/-! Positive radius gives a genuine SU(2) point and a unique minimizer of the weighted chord objective. The matrix need not itself be unitary before this normalization. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

variable {M : Mat2}

theorem radius_sq (h : 0 < squared M) : normRadius M ^ 2 = squared M :=
  Real.sq_sqrt h.le

theorem radius_pos (h : 0 < squared M) : 0 < normRadius M := Real.sqrt_pos.mpr h

theorem undo_norm (h : 0 < squared M) : normRadius M • normalize M = M := by
  rw [normalize,smul_inv_smul₀ (radius_pos h).ne']

theorem normalized_link (q : realQuaternion M) (h : 0 < squared M) :
    ∃ g : SU2, fundamental g = normalize M := by
  have det : (normalize M).det = 1 := by
    rw [normalize,← Complex.coe_smul,Matrix.det_smul,Fintype.card_fin,det_real q,
      ← radius_sq h,Complex.ofReal_inv,Complex.ofReal_pow]
    have hn : (normRadius M : ℂ) ≠ 0 := by exact_mod_cast (radius_pos h).ne'
    field_simp
  have q' : realQuaternion (normalize M) := by
    change HeldChart.adj ((normRadius M)⁻¹ • M) = star ((normRadius M)⁻¹ • M)
    rw [star_smul,star_trivial,← Complex.coe_smul,map_smul,Complex.coe_smul]
    exact congrArg (fun A => (normRadius M)⁻¹ • A) q
  have u : normalize M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [← q',Matrix.mul_adjugate,det,one_smul]
  exact ⟨⟨⟨normalize M,u⟩,det⟩,rfl⟩

def loss (M : Mat2) (g : SU2) := 1 - scalar (M*star (fundamental g))

theorem closest {q : SU2} (e : fundamental q = normalize M) (h : 0 < squared M)
    (g : SU2) : loss M q ≤ loss M g ∧ (loss M q = loss M g ↔ q = g) := by
  have a (k : SU2) : loss M k = 1 - normRadius M * scalar (fundamental (q*k⁻¹)) := by
    rw [loss,fund_mul,fund_inv,e,← smul_eq_mul (normRadius M),← map_smul,← smul_mul_assoc,undo_norm h]
  rw [a,a,mul_inv_cancel,fund_one,scalar_one,mul_one]
  refine ⟨sub_le_sub_left (mul_le_of_le_one_right (radius_pos h).le (scalar_le _)) _,?_⟩
  constructor
  · intro u
    have y : scalar (fundamental (q*g⁻¹)) = 1 := by nlinarith [radius_pos h]
    exact mul_inv_eq_one.mp (scalar_eq y)
  rintro rfl
  rw [mul_inv_cancel,fund_one,scalar_one,mul_one]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.radius_sq
#print axioms XuGap.PatchGap.radius_pos
#print axioms XuGap.PatchGap.undo_norm
#print axioms XuGap.PatchGap.normalized_link
#print axioms XuGap.PatchGap.loss
#print axioms XuGap.PatchGap.closest
