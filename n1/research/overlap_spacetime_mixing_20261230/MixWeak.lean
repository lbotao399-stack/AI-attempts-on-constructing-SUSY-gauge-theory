import GoT.Lib.Smear

/-!
# Transport a weak limit through a moving test vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type} {F : Filter ι}

def Weak (F : Filter ι) (u : ι → H) (z : H) : Prop :=
  ∀ w : H, Tendsto (fun i => ⟪u i,w⟫_ℂ) F (𝓝 ⟪z,w⟫_ℂ)

theorem move_test {u w : ι → H} {z y : H} (a : Weak F u z)
    {C : ℝ} (b : ∀ i, ‖u i‖ ≤ C) (c : Tendsto w F (𝓝 y)) :
    Tendsto (fun i => ⟪u i,w i⟫_ℂ) F (𝓝 ⟪z,y⟫_ℂ) := by
  have h := (tendsto_const_nhds (x := C) (f := F)).mul (c.sub_const y).norm
  rw [sub_self,norm_zero,mul_zero] at h
  apply (a y).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards with i
  rw [dist_comm,dist_eq_norm,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b i) (norm_nonneg _))

#print axioms SpacetimeMixing.Weak
#print axioms SpacetimeMixing.move_test
end SpacetimeMixing
