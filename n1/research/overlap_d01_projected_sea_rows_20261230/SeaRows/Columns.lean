import SeaRows.Cells
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Column form of the row norm and Parseval on the full native spectrum. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ}

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Slot n)

abbrev act (A : Op n) := Matrix.toEuclideanLin A

theorem apply_mul (A B : Op n) (x : Vec n) : act (A * B) x = act A (act B x) := by
  ext i
  simp only [act,Matrix.toEuclideanLin_apply]
  change ((A*B)*ᵥ (fun j => x j)) i = (A*ᵥ (B*ᵥ fun j => x j)) i
  rw [Matrix.mulVec_mulVec]

theorem apply_one (x : Vec n) : act (1 : Op n) x = x := by
  ext i
  simp [act,Matrix.toEuclideanLin_apply]

theorem apply_smul (A : Op n) (z : ℂ) (x : Vec n) : act (z • A) x = z • act A x := by
  simp only [act,map_smul,LinearMap.smul_apply]

theorem adj_left (A : Op n) (x y : Vec n) : ⟪act (star A) x,y⟫_ℂ = ⟪x,act A y⟫_ℂ := by
  rw [act,Matrix.star_eq_conjTranspose,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

theorem adj_square (A : Op n) (x : Vec n) :
    ⟪x,act (A * star A) x⟫_ℂ = ((‖act (star A) x‖^2 : ℝ) : ℂ) := by
  rw [apply_mul,← adj_left,inner_self_eq_norm_sq_to_K]
  norm_cast

theorem unit_length (A : Op n) (hA : star A * A = 1) (x : Vec n) :
    ‖act A x‖ = ‖x‖ := by
  have eq := adj_square (star A) x
  rw [star_star,hA,apply_one,inner_self_eq_norm_sq_to_K] at eq
  change (‖x‖ : ℂ)^2 = ((‖act A x‖ ^ 2:ℝ):ℂ) at eq
  rw [← Complex.ofReal_pow] at eq
  have h : ‖x‖ ^ 2 = ‖act A x‖ ^ 2 := Complex.ofReal_injective eq
  nlinarith [norm_nonneg x,norm_nonneg (act A x)]

variable [NeZero n]

theorem project_inner (U : Config n) (c : ℝ) (x y : Vec n) :
    ⟪act (heightProjection U c) x,act (heightProjection U c) y⟫_ℂ =
      ⟪x,act (heightProjection U c) y⟫_ℂ := by
  simpa only [height_self,← apply_mul,height_idem] using
    adj_left (heightProjection U c) x (act (heightProjection U c) y)

theorem resolution (U : Config n) (x : Vec n) :
    ∑ c ∈ spectrumRows U, act (heightProjection U c) x = x := by
  unfold act
  rw [← LinearMap.sum_apply,← map_sum,spectral_partition,apply_one]

theorem parseval (U : Config n) (x : Vec n) :
    ∑ c ∈ spectrumRows U, ‖act (heightProjection U c) x‖^2 = ‖x‖^2 := by
  have h : ∑ c ∈ spectrumRows U,
      ⟪act (heightProjection U c) x,act (heightProjection U c) x⟫_ℂ = ⟪x,x⟫_ℂ := by
    simp only [project_inner,← inner_sum,resolution]
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

#print axioms XuGap.SeaRows.Vec
#print axioms XuGap.SeaRows.act
#print axioms XuGap.SeaRows.apply_mul
#print axioms XuGap.SeaRows.apply_one
#print axioms XuGap.SeaRows.apply_smul
#print axioms XuGap.SeaRows.adj_left
#print axioms XuGap.SeaRows.adj_square
#print axioms XuGap.SeaRows.unit_length
#print axioms XuGap.SeaRows.project_inner
#print axioms XuGap.SeaRows.resolution
#print axioms XuGap.SeaRows.parseval

end XuGap.SeaRows
