import PhysicalSector.Centering
import PhysicalSector.Positive

/-! Clear both A expectations before any complex continuation.
The order of the two magnetic insertions is fixed. -/
noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag.Energy LatticeDag.Xi
open XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

variable {n m : ℕ} [NeZero n] [NeZero m]

def cleared (f g : Obs n) (v w : Obs m) (β : ℂ) : ℂ :=
  zA n β ^ 2 * integralP (v*w) β -
    zA n β * integralA g β * integralP v β -
    zA n β * integralA f β * integralP w β +
    integralA f β * integralA g β * zP m β

theorem cleared_entire (f g : Obs n) (v w : Obs m) :
    Differentiable ℂ (cleared f g v w) := by
  have a := (actual_derivatives n).1
  have p := (actual_derivatives m).2.1
  have F := (inserted_derivatives f).1
  have G := (inserted_derivatives g).1
  have V := (inserted_derivatives v).2.1
  have W := (inserted_derivatives w).2.1
  have T := (inserted_derivatives (v*w)).2.1
  exact (((((a.pow 2).mul T).sub ((a.mul G).mul V)).sub ((a.mul F).mul W))).add ((F.mul G).mul p)

theorem cleared_pair {P : Programme} (X : Auxiliary P) (i N : ℕ) :
    cleared (plusSmear X i N X.f 1) (plusSmear X i N X.g 1)
      (rawP X i N X.f) (rawP X i N X.g) (P.tr.β i N) =
    zA (P.tr.size i N) (P.tr.β i N) ^ 2 * pairInt X i N := by
  have hn : zA (P.tr.size i N) (P.tr.β i N) ≠ 0 := by
    have h : 0 < (zA (P.tr.size i N) (P.tr.β i N)).re :=
      (real_positive (P.tr.lattice i N) (P.tr.β i N)).1
    exact fun e => by simp [e] at h
  rw [pair_expansion]
  dsimp only [cleared]
  field_simp
  ring

theorem integralA_scale (f : Obs n) (c : ℂ) (β : ℝ) :
    integralA (c • f) β = c * integralA f β := by
  simp only [integralA_real, map_smul, smul_eq_mul]
  simp_rw [mul_left_comm _ c]
  exact MeasureTheory.integral_const_mul _ _

theorem integralP_scale (v : Obs m) (c : ℂ) (β : ℝ) :
    integralP (c • v) β = c * integralP v β :=
  map_smul (insertionP m β) c v

theorem cleared_scale (f g : Obs n) (v w : Obs m) (c : ℂ) (β : ℝ) :
    cleared (c • f) (c • g) (c • v) (c • w) β = c^2 * cleared f g v w β := by
  unfold cleared
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [integralA_scale, integralP_scale]
  ring

#print axioms PhysicalSector.cleared
#print axioms PhysicalSector.cleared_entire
#print axioms PhysicalSector.cleared_pair
#print axioms PhysicalSector.integralA_scale
#print axioms PhysicalSector.integralP_scale
#print axioms PhysicalSector.cleared_scale
end PhysicalSector
