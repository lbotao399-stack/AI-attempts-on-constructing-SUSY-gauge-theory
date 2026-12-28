import XuGap.SmoothDomain

/-! Represent the entire original smooth domain as a closed linear subspace with its countable family of shell seminorms. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped BoundedContinuousFunction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : UnitResolution H)
def smoothGraph : Submodule ℂ (H × (ℕ → ℕ →ᵇ H)) where
  carrier := {z | ∀ p j : ℕ, z.2 p j = ((1+(j:ℂ))^p) • R.band j z.1}
  zero_mem' := by intro p j; simp
  add_mem' := by
    intro x y hx hy p j
    change x.2 p j + y.2 p j = _ • R.band j (x.1 + y.1)
    rw [hx,hy,map_add,smul_add]
  smul_mem' := by
    intro c x hx p j
    change c • x.2 p j = _ • R.band j (c • x.1)
    rw [hx,map_smul,smul_comm]

theorem graph_closed : IsClosed (smoothGraph R : Set (H × (ℕ → ℕ →ᵇ H))) := by
  change IsClosed {z : H × (ℕ → ℕ →ᵇ H) | ∀ p j : ℕ,
    z.2 p j = ((1+(j:ℂ))^p) • R.band j z.1}
  simp only [setOf_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun j =>
    isClosed_eq (BoundedContinuousFunction.continuous_eval_const.comp
      ((continuous_apply p).comp continuous_snd)) (by fun_prop)

theorem graph_weight (z : smoothGraph R) (p j : ℕ) :
    (1+(j:ℝ))^p * ‖R.band j z.val.1‖ = ‖z.val.2 p j‖ := by
  rw [z.property p j,norm_smul,norm_pow]
  have e : ‖1+(j:ℂ)‖ = 1+(j:ℝ) := by
    exact_mod_cast Complex.norm_of_nonneg (by positivity : 0 ≤ 1+(j:ℝ))
  rw [e]

def graphRead : smoothGraph R →ₗ[ℂ] R.smooth where
  toFun z := ⟨z.val.1,fun p => ⟨‖z.val.2 p‖,fun j =>
    (graph_weight R z p j).trans_le ((z.val.2 p).norm_coe_le_norm j)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem graph_surjective : Function.Surjective (graphRead R) := by
  intro x
  let v (p j : ℕ) := ((1+(j:ℂ))^p) • R.band j x
  have bound (p j : ℕ) : ‖v p j‖ ≤ R.pieces.p p x := by
    have e : ‖1+(j:ℂ)‖ = 1+(j:ℝ) := by
      exact_mod_cast Complex.norm_of_nonneg (by positivity : 0 ≤ 1+(j:ℝ))
    unfold v
    rw [norm_smul,norm_pow,e]
    exact R.pieces.dom p j x
  let f (p : ℕ) := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (v p) (R.pieces.p p x) (bound p)
  exact ⟨⟨(x.val,f),fun _ _ => rfl⟩,rfl⟩

theorem graph_seminorm (z : smoothGraph R) (p : ℕ) :
    R.pieces.p p (graphRead R z) ≤ ‖z.val.2 p‖ := by
  apply R.pieces.least
  intro j
  exact (graph_weight R z p j).trans_le ((z.val.2 p).norm_coe_le_norm j)

#print axioms XuGap.NativeSchwartz.smoothGraph
#print axioms XuGap.NativeSchwartz.graph_closed
#print axioms XuGap.NativeSchwartz.graph_weight
#print axioms XuGap.NativeSchwartz.graphRead
#print axioms XuGap.NativeSchwartz.graph_surjective
#print axioms XuGap.NativeSchwartz.graph_seminorm
end XuGap.NativeSchwartz
