import JetPower

/-!
# Evaluating the homogeneous jet at zero selects exactly one order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

theorem flat_last (ds : List (Fin 4)) (μ : Fin 4) (v : VectorField) :
    flat (ds ++ [μ]) v = flat ds (partialD μ v) := by
  simp only [flat,List.foldr_append,List.foldr_cons,List.foldr_nil]

theorem flat_mono (q : Direction) (v : Colour) (ds : List (Fin 4)) (n : ℕ) :
    flat ds (mono q n v) 0 = if ds.length = n then
        ((n.factorial : ℂ) * (ds.map q).prod) • v else 0 := by
  induction ds using List.reverseRecOn generalizing n with
  | nil =>
    cases n <;> simp [flat,mono]
  | append_singleton ds μ ih =>
    rw [flat_last,partial_mono,flat_smul _ (smooth_mono _ _ _),Pi.smul_apply,ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,List.length_append,List.length_singleton,Nat.add_right_cancel_iff,
        List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,Nat.factorial_succ,
        Nat.cast_mul,Nat.cast_succ]
      split_ifs
      · rw [smul_smul]
        congr 1
        ring
      · exact smul_zero _

theorem spin_value (w : Wave) (a : Fin 3) (ds : List (Fin 4)) (v : Weyl) :
    readWave w (embedColour a (multiply (moment ds) v)) =
      if a = w.2.1 then (ds.map (ray w.1)).prod * spinEval w.1 (chirality w.2.2 v) else 0 := by
  unfold readWave
  by_cases h : a = w.2.1
  · subst a
    have eq : chirality w.2.2 (multiply (moment ds) v) = moment ds * chirality w.2.2 v := by
      cases hd : w.2.2 <;> rfl
    simp only [LinearMap.comp_apply,LinearMap.proj_apply,embedColour,LinearMap.single_apply,
      Pi.single_eq_same,eq,AlgHom.toLinearMap_apply,map_mul,if_true]
    simp [moment,map_list_prod,ray,Function.comp_def]
    left; rfl
  · simp [h,Ne.symm h,embedColour,Pi.single_eq_of_ne]

#print axioms LinearJets.flat_last
#print axioms LinearJets.flat_mono
#print axioms LinearJets.spin_value
end LinearJets
