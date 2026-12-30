import ParityRank.Frame

/-! Both estimates use the same singular-value threshold and keep all ties on the low side. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (U : Matrix ι ι ℂ) (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
  {τ : ℝ} {f g : ι → ℝ}

def gate (τ d : ℝ) : ℝ := if τ^2 < d then 1 else 0

def liftGate (τ d : ℝ) : ℝ := if τ^2 < d then d⁻¹ else 0

def slab (τ : ℝ) (f : ι → ℝ) := weight U (fun i => gate τ (f i))

theorem slab_real (τ : ℝ) (f : ι → ℝ) : (slab U τ f)ᴴ = slab U τ f :=
  weight_real U _

include hl

theorem slab_project (τ : ℝ) (f : ι → ℝ) : slab U τ f * slab U τ f = slab U τ f := by
  unfold slab
  rw [weight_mul U hl]
  apply congrArg (weight U)
  funext i
  unfold gate
  split <;> simp

theorem slab_range (τ : ℝ) (f : ι → ℝ) :
    slab U τ f = weight U f * weight U (fun i => liftGate τ (f i)) := by
  rw [weight_mul U hl,slab]
  apply congrArg (weight U)
  funext i
  unfold gate liftGate
  split
  next h => exact (mul_inv_cancel₀ (by nlinarith : f i ≠ 0)).symm
  simp

theorem slab_lower (τ : ℝ) (f : ι → ℝ) :
    PosSemidef (slab U τ f * weight U f * slab U τ f -
       ((τ^2:ℝ):ℂ) • slab U τ f) := by
  rw [slab,weight_mul U hl,weight_mul U hl,weight_scale,weight_sub]
  apply weight_pos
  intro i
  unfold gate
  split
  next h => simpa using h.le
  simp

include hr in
theorem slab_upper (τ : ℝ) (f : ι → ℝ) :
    PosSemidef (((τ^2:ℝ):ℂ) • (1 : Matrix ι ι ℂ) -
       (1-slab U τ f) * weight U f * (1-slab U τ f)) := by
  rw [← weight_one U hr,slab,weight_sub,weight_mul U hl,weight_mul U hl,
    weight_scale,weight_sub]
  apply weight_pos
  intro i
  unfold gate
  split
  · simp [sq_nonneg]
  next h => simpa using le_of_not_gt h

#print axioms ParityRank.gate
#print axioms ParityRank.liftGate
#print axioms ParityRank.slab
#print axioms ParityRank.slab_real
#print axioms ParityRank.slab_project
#print axioms ParityRank.slab_range
#print axioms ParityRank.slab_lower
#print axioms ParityRank.slab_upper

end ParityRank
end
