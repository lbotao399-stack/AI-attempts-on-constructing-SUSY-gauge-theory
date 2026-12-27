import XuGap.BoostPatch
import XuGap.NestedShell
import XuGap.TransferBand

/-!
# A second translation in the boosted spatial frame

Insert an explicit displacement into the original transfer expansion.
The two variables use the same plane waves. No second spectral
approximation of the product is needed.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace
namespace XuGap

abbrev TimeAxes := Momentum ≃ₗᵢ[ℝ] Momentum

def spatialOffset (e : ℝ) (y : Spatial) : Momentum :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ![y 2 * (e⁻¹-e)/2,y 0,y 1,y 2 * (e⁻¹+e)/2]

theorem spatialOffset_zero (e : ℝ) : spatialOffset e 0 = 0 := by
  ext i
  fin_cases i <;> simp [spatialOffset]

theorem spatialOffset_pair (e : ℝ) (k : Momentum) (y : Spatial) :
    ⟪spatialOffset e y,k⟫_ℝ = ⟪y,boostSpace e k⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_three]
  simp only [RCLike.inner_apply,conj_trivial]
  change k 0 * (y 2 * (e⁻¹-e)/2) + k 1*y 0 + k 2*y 1 + k 3*(y 2 * (e⁻¹+e)/2) =
    k 1*y 0 + k 2*y 1 + (((k 0 + k 3)/e - e*(k 0-k 3))/2)*y 2
  simp only [div_eq_mul_inv]
  ring

theorem mixed_phase (e : ℝ) (R : TimeAxes) (k x : Momentum) (y : Spatial) :
    offsetPhase k (x + R.symm (spatialOffset e y)) =
      offsetPhase k x * spatialPhase (boostSpace e (R k)) y := by
  have h := R.inner_map_map (R.symm (spatialOffset e y)) k
  rw [R.apply_symm_apply,spatialOffset_pair] at h
  rw [offsetPhase_add]
  simp only [offsetPhase,spatialPhase,← h]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {e : ℝ} {A : Momentum → Y}

def shiftedBand (e : ℝ) (R : TimeAxes) (A : Momentum → Y) (x : Momentum) (y : Spatial) :=
  A (x + R.symm (spatialOffset e y))

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem shiftedBand_base (e : ℝ) (R : TimeAxes) (A : Momentum → Y) (x : Momentum) :
    shiftedBand e R A x 0 = A x := by
  rw [shiftedBand,spatialOffset_zero,map_zero,add_zero]

def TransferBand.boost (T : TransferBand e A) (R : TimeAxes) (h : ∀ k, R k 0 = k 0) :
    BoostOrbit e (shiftedBand e R A) where
  axes := R
  time := h
  waves := T.waves
  bound := T.M
  bounded n x y := by
    simp_rw [← mixed_phase]
    exact T.bounded n _
  limit x y := by
    simp_rw [← mixed_phase]
    exact T.limit _

#print axioms XuGap.spatialOffset_zero
#print axioms XuGap.spatialOffset_pair
#print axioms XuGap.mixed_phase
#print axioms XuGap.shiftedBand_base
end XuGap
