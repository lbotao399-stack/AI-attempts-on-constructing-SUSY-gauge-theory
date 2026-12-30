import JetSolutions

/-!
# Exact realization of finite even and odd symbol data by complex solutions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

theorem jet_test (w : Wave) (n : ℕ) (e : Bool) (x : Factor) :
    jet (testWave w n e) e x =
      multiplier n e * (if order x = n then readWave w (packet e x) else 0) := by
  rcases x with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · cases e
    · simp [jet,packet]
    · simp only [jet,testWave,packet,order,↓reduceIte,vector_curl,flat_smul _ (smooth_mono _ _ _),
        Pi.smul_apply,flat_mono,spin_value,multiplier,strength]
      by_cases r : ds.length = n
      · rw [if_pos r,if_pos r]
        by_cases k : a = w.2.1 <;> simp [basisVector,Pi.single_apply,k]
        ring
      · simp [r]
  · cases e
    · simp only [jet,testWave,packet,order,Bool.false_eq_true,↓reduceIte,fermion,
        flat_smul _ (smooth_mono _ _ _),Pi.smul_apply,flat_mono,spin_value,multiplier,polar]
      by_cases r : ds.length = n
      · rw [if_pos r,if_pos r]
        by_cases k : a = w.2.1 <;> simp [basisVector,Pi.single_apply,k]
        ring
      · simp [r]
    · simp [jet,packet]

theorem tested_rows (e : Bool) (s : Finset Factor) (w : Wave) (n : ℕ) :
    (fun i : ↥s => if order i.val = n then readWave w (packet e i.val) else 0) ∈ values e s := by
  refine ⟨(multiplier n e)⁻¹ • testWave w n e,
    solution_smul (test_solution w n e) _,fun i => ?_⟩
  rw [jet_smul (test_solution w n e),jet_test,inv_mul_cancel_left₀ (multiplier_ne n e)]

theorem realize (e : Bool) (s : Finset Factor) (f : Module.Dual ℂ Lett) :
    ∃ A, solution e A ∧ ∀ x ∈ s, jet A e x = f (packet e x) := by
  obtain ⟨A,h,a⟩ := on_samples s e (values e s) (tested_rows e s) f
  exact ⟨A,h,fun x hx => a ⟨x,hx⟩⟩

theorem support (P : Raw) :
    ∃ s : Finset Factor, ∀ (m : ℕ) (f g : Raw →ₐ[ℂ] Smooth.Grassmann m),
      (∀ i ∈ s, f (FreeAlgebra.ι ℂ i) = g (FreeAlgebra.ι ℂ i)) → f P = g P := by
  classical
  induction P using FreeAlgebra.induction with
  | grade0 c => exact ⟨∅,fun _ _ _ _ => by rw [AlgHom.commutes,AlgHom.commutes]⟩
  | grade1 i => exact ⟨{i},fun _ _ _ h => h i (by simp)⟩
  | add x y hx hy =>
    obtain ⟨s,a⟩ := hx
    obtain ⟨t,b⟩ := hy
    refine ⟨s ∪ t, fun m f g h => ?_⟩
    rw [map_add,map_add,a m f g (fun i hi => h i (Finset.mem_union_left _ hi)),
      b m f g (fun i hi => h i (Finset.mem_union_right _ hi))]
  | mul x y hx hy =>
    obtain ⟨s,a⟩ := hx
    obtain ⟨t,b⟩ := hy
    refine ⟨s ∪ t, fun m f g h => ?_⟩
    rw [map_mul,map_mul,a m f g (fun i hi => h i (Finset.mem_union_left _ hi)),
      b m f g (fun i hi => h i (Finset.mem_union_right _ hi))]

#print axioms LinearJets.jet_test
#print axioms LinearJets.tested_rows
#print axioms LinearJets.realize
#print axioms LinearJets.support
end LinearJets
