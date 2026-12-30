import OsBlend
import OsAvoid

/-!
# An arbitrarily small perturbation makes the upper entry nonzero throughout the interior
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {x y : available}

def regularEntry (p : _root_.Path x y) : Prop :=
  ∀ t : I, t ≠ 0 → t ≠ 1 → (p t).val.1 ≠ 0

theorem column_lower (p : _root_.Path x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ ‖(p t).val.1‖ + ‖(p t).val.2.1‖ := by
  have a := continuous_subtype_val.comp p.continuous
  have c : Continuous (fun t => ‖(p t).val.1‖ + ‖(p t).val.2.1‖) :=
    a.fst.norm.add a.snd.fst.norm
  obtain ⟨t,_,q⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty c.continuousOn
  refine ⟨_,?_,fun z => q (Set.mem_univ z)⟩
  rcases (p t).property with b|b
  · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr b) (norm_nonneg _)
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr b)

theorem blend_ne (s : I) {a b : ℂ} (h : ‖b-a‖ < ‖a‖) : blend s a b ≠ 0 := by
  intro u
  have j : a = -((s:ℝ) • (b-a)) := eq_neg_of_add_eq_zero_left u
  have m := congrArg norm j
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1] at m
  have v := mul_le_of_le_one_left (norm_nonneg (b-a)) s.property.2
  exact (not_lt_of_ge (m.trans_le v)) h

theorem perturb (p : _root_.Path x y) :
    ∃ q : _root_.Path x y, regularEntry q ∧ p.Homotopic q := by
  obtain ⟨ε,a,h⟩ := column_lower p
  have c : Continuous (fun t => (p t).val) := continuous_subtype_val.comp p.continuous
  obtain ⟨g,d,o,i,e,b⟩ := avoid_zero _ c.fst ε a
  let F := fun t => (g t,(p t).val.2)
  have p0 : F 0 = x.val := by simp [F,o]
  have p1 : F 1 = y.val := by simp [F,i]
  obtain ⟨q,r⟩ := parameter_path F (d.prodMk c.snd) p0 p1
    (fun t v w => Or.inl (b t v w))
  refine ⟨q,?_,straight p q ?_⟩
  · intro t z u
    rw [r]
    exact b t z u
  · intro s t _ _
    rw [r]
    change blend s (p t).val.1 (g t) ≠ 0 ∨ blend s (p t).val.2.1 (p t).val.2.1 ≠ 0
    rw [blend_self]
    by_cases z : (p t).val.2.1 = 0
    · have k := h t
      rw [z,norm_zero,add_zero] at k
      exact Or.inl (blend_ne s ((e t).trans_le k))
    exact Or.inr z

#print axioms OsReflection.regularEntry
#print axioms OsReflection.column_lower
#print axioms OsReflection.blend_ne
#print axioms OsReflection.perturb
end OsReflection
