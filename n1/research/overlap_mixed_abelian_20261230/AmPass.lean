import AmSwap
import AmTwistWord
import AmAxis
import AmAt

/-!
# Spacelike exchange for a whole finite sum of compact words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem pass_poly (s : Seed T) (a : Graded T) (p : X ∈ localPoly T)
    {g : Test} (b : HasCompactSupport g) (V : T.L) :
    ∀ᶠ t : ℝ in atTop,
      (atPoint T (ray t) X * T.field (part T false V) g =
       T.field (part T false V) g * atPoint T (ray t) X) ∧
      (atPoint T (ray t) X * T.field (part T true V) g =
       T.field (part T true V) g * atPoint T (ray t) (twist T X)) := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,c,rfl⟩ := hx
    have e (t : ℝ) (m : List (T.L × Test)) :
        atPoint T (ray t) (word T m) = translateWord T m (ray t) :=
      LinearMap.ext (transport_shift s _ m)
    simp_rw [twist_word a,e]
    exact pass_field a ray_escape b V l c
  | zero => simp [atPoint,twist]
  | add x y _ _ i j =>
    filter_upwards [i,j] with t h k
    simp only [twist,atPoint,mul_add,add_mul] at h k ⊢
    exact ⟨congrArg₂ (· + ·) h.1 k.1,congrArg₂ (· + ·) h.2 k.2⟩
  | smul c x _ i =>
    filter_upwards [i] with t h
    simp only [twist,atPoint,mul_smul_comm,smul_mul_assoc] at h ⊢
    exact ⟨congrArg (c • ·) h.1,congrArg (c • ·) h.2⟩

#print axioms MixedVacuum.pass_poly
end MixedVacuum
