import LatticeGap.Final

/-! The adjoint matrices are orthogonal, and contain the three rotations by a half turn. -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 Complex

namespace LatticeGap

/-- The entries of an SU(2) matrix. -/
theorem su2_coords (u : SU2) : ∃ p q r s : ℝ, p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 1 ∧
    fundamental u = !![⟨p, q⟩, ⟨r, s⟩; ⟨-r, s⟩, ⟨p, -q⟩] := by
  have h1 : star (fundamental u) * fundamental u = 1 := u.1.2.1
  have hd : (fundamental u).det = 1 := u.2
  have h2 : star (fundamental u) = (fundamental u).adjugate := by
    calc star (fundamental u) = star (fundamental u) * (fundamental u * (fundamental u).adjugate) := by
          rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  generalize fundamental u = M at *
  rw [Matrix.adjugate_fin_two] at h2
  have e0 := congrFun (congrFun h2 0) 0
  have e1 := congrFun (congrFun h2 1) 0
  simp [Matrix.star_apply] at e0 e1
  rw [Matrix.det_fin_two] at hd
  have h11 : M 1 1 = ⟨(M 0 0).re, -(M 0 0).im⟩ := by rw [← e0]; rfl
  have h10 : M 1 0 = ⟨-(M 0 1).re, (M 0 1).im⟩ := by
    have r := congrArg Complex.re e1
    have i := congrArg Complex.im e1
    simp at r i
    apply Complex.ext <;> simp <;> linarith
  refine ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im, ?_, ?_⟩
  · have := congrArg Complex.re hd
    rw [h11, h10] at this
    simp at this
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h11, h10]

theorem star_two (a b c d : ℂ) : star !![a, b; c, d] = !![star a, star c; star b, star d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The rotation of the quaternion `p + i (s σ₁ + r σ₂ + q σ₃)`. -/
def rotR (p q r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p ^ 2 + s ^ 2 - r ^ 2 - q ^ 2, 2 * s * r + 2 * p * q, 2 * s * q - 2 * p * r;
    2 * s * r - 2 * p * q, p ^ 2 + r ^ 2 - s ^ 2 - q ^ 2, 2 * r * q + 2 * p * s;
    2 * s * q + 2 * p * r, 2 * r * q - 2 * p * s, p ^ 2 + q ^ 2 - s ^ 2 - r ^ 2]

theorem adj_rotR {u : SU2} {p q r s : ℝ}
    (hu : fundamental u = !![⟨p, q⟩, ⟨r, s⟩; ⟨-r, s⟩, ⟨p, -q⟩]) (a b : Fin 3) :
    adjColor u a b = rotR p q r s a b := by
  unfold adjColor
  rw [hu, star_two]
  fin_cases a <;> fin_cases b <;>
    simp [traceReal, colorBasis, rotR, Matrix.mul_fin_two, Matrix.trace_fin_two_of] <;> ring

theorem adj_orthogonal (u : SU2) (b c : Fin 3) :
    ∑ a, adjColor u a b * adjColor u a c = if b = c then 1 else 0 := by
  obtain ⟨p, q, r, s, h, hu⟩ := su2_coords u
  simp only [adj_rotR hu, Fin.sum_univ_three]
  fin_cases b <;> fin_cases c <;> simp [rotR] <;>
    first
    | ring1
    | linear_combination (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + 1) * h

/-- The element `i σ_c`. -/
theorem halfTurn_exists (c : Fin 3) : ∃ u : SU2, fundamental u = colorBasis c := by
  apply XuGap.ActualSU2HaarU01.mat_surjective_special
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases c <;> fin_cases i <;> fin_cases j <;>
      simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · fin_cases c <;> simp [colorBasis, Matrix.det_fin_two]

def halfTurn (c : Fin 3) : SU2 := (halfTurn_exists c).choose

theorem adj_halfTurn (c a b : Fin 3) :
    adjColor (halfTurn c) a b = if a = b then (if a = c then 1 else -1) else 0 := by
  unfold adjColor
  rw [show fundamental (halfTurn c) = colorBasis c from (halfTurn_exists c).choose_spec]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [traceReal, colorBasis, star_two, Matrix.mul_fin_two, Matrix.trace_fin_two_of] <;>
    norm_num

end LatticeGap
