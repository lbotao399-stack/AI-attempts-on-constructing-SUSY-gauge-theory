import JtCore

/-!
# Testing Grassmann-valued limits without choosing a norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

variable {A : Type} [Ring A] [Algebra ℂ A]

def curves (A : Type) [Ring A] [Algebra ℂ A] : Submodule ℂ (ℝ → A) :=
  Submodule.span ℂ {x | ∃ (c : ℝ → ℂ) (a : A), ContinuousAt c 0 ∧ x = fun s => c s • a}

theorem curve_smul {c : ℝ → ℂ} (hc : ContinuousAt c 0) (a : A) :
    (fun s => c s • a) ∈ curves A :=
  Submodule.subset_span ⟨c,a,hc,rfl⟩

theorem curve_const (a : A) : (fun _ : ℝ => a) ∈ curves A := by
  simpa using curve_smul (A := A) (c := fun _ => 1) continuousAt_const a

theorem curve_mul {x y : ℝ → A} (hx : x ∈ curves A) (hy : y ∈ curves A) :
    x * y ∈ curves A := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ curves A) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨f,a,hf,rfl⟩
    let u := fun s => f s • a
    refine Submodule.span_induction (p := fun y _ => u * y ∈ curves A) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨g,b,hg,rfl⟩
      have h : u * (fun s => g s • b) = fun s => (f s * g s) • (a * b) := by
        funext s; simp only [u,Pi.mul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (g s) (f s)]
      rw [h]
      exact curve_smul (hf.mul hg) _
    · change u * 0 ∈ curves A; simp
    · intro v w _ _ h k
      change u * (v + w) ∈ curves A
      rw [mul_add]; exact add_mem h k
    · intro c v _ h
      change u * (c • v) ∈ curves A
      rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  · change 0 * y ∈ curves A; simp
  · intro v w _ _ h k
    change (v + w) * y ∈ curves A
    rw [add_mul]; exact add_mem h k
  · intro c v _ h
    change (c • v) * y ∈ curves A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

theorem curve_test {x : ℝ → A} (hx : x ∈ curves A) (l : Module.Dual ℂ A) :
    ContinuousAt (fun s => l (x s)) 0 := by
  refine Submodule.span_induction (p := fun x _ => ContinuousAt (fun s => l (x s)) 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c,a,hc,rfl⟩
    simp only [map_smul,smul_eq_mul]
    exact hc.mul continuousAt_const
  · exact continuousAt_const
  · intro v w _ _ h k
    simp only [Pi.add_apply,map_add];exact h.add k
  · intro z v _ h
    simp only [Pi.smul_apply,map_smul,smul_eq_mul];exact continuousAt_const.mul h

#print axioms LinearJets.curves
#print axioms LinearJets.curve_smul
#print axioms LinearJets.curve_const
#print axioms LinearJets.curve_mul
#print axioms LinearJets.curve_test
end LinearJets
