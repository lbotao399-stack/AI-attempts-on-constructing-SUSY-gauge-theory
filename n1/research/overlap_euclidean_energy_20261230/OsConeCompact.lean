import OsConeClaim
import OsSplit

/-!
# Compact support estimates for finite ordered label lists
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
variable {c : ℝ}

theorem uniform_upper (f : E4 → ℝ) (l : List L)
    (h : ∀ a ∈ l, IsCompact (R.foot a) ∧ ContinuousOn f (R.foot a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ l, ∀ x ∈ R.foot a, f x < C := by
  induction l with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons a l ih =>
    obtain ⟨C,p,b⟩ := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    obtain ⟨k,c⟩ := h a List.mem_cons_self
    obtain ⟨D,d⟩ := (k.image_of_continuousOn c).bddAbove
    refine ⟨max C (D+1),lt_of_lt_of_le p (le_max_left _ _),?_⟩
    intro i e x u
    rcases List.mem_cons.mp e with rfl|j
    · exact lt_of_lt_of_le ((d ⟨x,u,rfl⟩).trans_lt (lt_add_one D)) (le_max_right _ _)
    · exact lt_of_lt_of_le (b i j x u) (le_max_left _ _)

theorem spatial_norm : Continuous (fun x : E4 => ‖x - time (x 0)‖) :=
  (continuous_subtype_val.comp spatial_continuous).norm

theorem exhaustion : ExhaustionClaim := by
  intro L R w
  let f : E4 → ℝ := fun x => ‖x - time (x 0)‖ / x 0
  have h (a : L) (m : a ∈ w.val) : IsCompact (R.foot a) ∧ ContinuousOn f (R.foot a) :=
    ⟨(w.property.2 a m).1,spatial_norm.continuousOn.div time_coordinate.continuousOn
      (fun x u => ne_of_gt ((w.property.2 a m).2 x u))⟩
  obtain ⟨C,p,b⟩ := uniform_upper f w.val h
  refine ⟨C⁻¹,inv_pos.mpr p,?_⟩
  intro a e x u
  have y := (div_lt_iff₀ ((w.property.2 a e).2 x u)).mp (b a e x u)
  exact (inv_mul_lt_iff₀ p).mpr y

theorem eventually_cone (w : Word R) (c : ℝ) :
    ∃ n : ℕ, ∀ a ∈ w.val, ∀ x ∈ R.foot a, c * ‖x - time (x 0)‖ < n + x 0 := by
  let f : E4 → ℝ := fun x => c * ‖x - time (x 0)‖
  have h (a : L) (m : a ∈ w.val) : IsCompact (R.foot a) ∧ ContinuousOn f (R.foot a) :=
    ⟨(w.property.2 a m).1,(continuous_const.mul spatial_norm).continuousOn⟩
  obtain ⟨C,_,b⟩ := uniform_upper f w.val h
  obtain ⟨n,y⟩ := exists_nat_gt C
  exact ⟨n,fun a e x u => lt_trans (lt_trans (b a e x u) y)
    (lt_add_of_pos_right _ ((w.property.2 a e).2 x u))⟩

#print axioms OsReflection.uniform_upper
#print axioms OsReflection.spatial_norm
#print axioms OsReflection.exhaustion
#print axioms OsReflection.eventually_cone
end OsReflection
