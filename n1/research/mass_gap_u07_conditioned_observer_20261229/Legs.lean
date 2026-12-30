import PairObserver.Spectrum
import SeaEnergy

/-! Two independent native labels in the original Majorana ordering. The right endpoint includes inverse charge. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure

def embed (u : Slot n → ℂ) : vec (Slot n) := (WithLp.equiv 2 _).symm u

def input (u : Slot n → ℂ) := embed (star u)

def output (u : Slot n → ℂ) := act (-charge) (embed u)

omit [NeZero n] in
theorem embed_norm (u : Slot n → ℂ) : ‖embed u‖ = rowSize u := by
  rw [rowSize,← Real.sqrt_sq (norm_nonneg (embed u)),PiLp.norm_sq_eq_of_L2]
  rfl

omit [NeZero n] in
theorem input_norm (u : Slot n → ℂ) : ‖input u‖ = rowSize u := by
  rw [input,embed_norm]
  simp [rowSize]

omit [NeZero n] in
theorem act_input (u : Slot n → ℂ) (A : Op n) :
    act Aᴴ (input u) = input (u ᵥ* A) := by
  rw [input,input,Matrix.star_vecMul]
  rfl

omit [NeZero n] in
theorem input_dot (v u : Slot n → ℂ) (A : Op n) :
    ⟪input v,act A (embed u)⟫_ℂ = (v ᵥ* A) ⬝ᵥ u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (A *ᵥ u) ⬝ᵥ star (star v) = _
  rw [star_star, dotProduct_comm,Matrix.dotProduct_mulVec]

omit [NeZero n] in
theorem output_norm (u : Slot n → ℂ) : ‖output u‖ = rowSize u := by
  have r : (-charge (n:=n))ᴴ * (-charge) = 1 := by
    change star (-charge) * (-charge (n:=n)) = 1
    rw [star_neg,charge_star,neg_neg,Matrix.mul_neg,← Matrix.neg_mul,charge_inverse]
  apply (sq_eq_sq₀ (norm_nonneg _) (XuGap.PositiveHistory.size_nonneg _)).mp
  rw [← embed_norm u]
  apply Complex.ofReal_injective
  rw [cast_square,cast_square,output,pull,← compose,r,unit_act]

theorem input_projection (u : Slot n → ℂ) (i : Bands U) :
    act ((native U).P i) (input u) = input (u ᵥ* heightProjection U i.val) := by
  have a := act_input u ((native U).P i)
  rw [(native U).self] at a
  exact a

theorem output_projection (ha : gaugeDensity β U ≠ 0) (u : Slot n → ℂ) (i : Bands U) :
    act ((native U).P i) (output u) = output (u ᵥ* heightProjection U i.val) := by
  rw [output,output,← compose,show (native U).P i = heightProjection U i.val from rfl,
    ← projection_charge β U ha,compose,← Matrix.mulVec_transpose]
  rfl

theorem actual_entry (ha : gaugeDensity β U ≠ 0) (v u : Slot n → ℂ) (A : Op n)
    (i j : Bands U) :
    entry (native U) A (input v) (output u) i j =
      ((v ᵥ* heightProjection U i.val) ᵥ* (A * (-charge))) ⬝ᵥ
        (u ᵥ* heightProjection U j.val) := by
  rw [entry,input_projection,output_projection ha,output,← compose,input_dot]

#print axioms PairObserver.embed
#print axioms PairObserver.input
#print axioms PairObserver.output
#print axioms PairObserver.embed_norm
#print axioms PairObserver.input_norm
#print axioms PairObserver.act_input
#print axioms PairObserver.input_dot
#print axioms PairObserver.output_norm
#print axioms PairObserver.input_projection
#print axioms PairObserver.output_projection
#print axioms PairObserver.actual_entry

end PairObserver
end
