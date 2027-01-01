import TargetGenerationWords.Vacuum

/-! The only use of the Hilbert error in the scalar generation problem is against the unit vector. Repeated and empty summands are allowed. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {α : Type} {T : Word α → ℂ} {θ : Word α → Word α}
abbrev SumOf (α : Type) := List (ℂ × Word α)

def osNorm (T : Word α → ℂ) (θ : Word α → Word α) (z : SumOf α) : ℝ :=
  √(form T θ (fun i => (z.get i).2) (fun i => (z.get i).1)).re

theorem norm_controls (H : OS T θ) {z : SumOf α} (hz : ∀ t ∈ z, future t.2) :
    ‖(z.map fun t => t.1 * T t.2).sum‖ ≤ osNorm T θ z := by
  let w := fun i => (z.get i).2
  let c := fun i => (z.get i).1
  have p : ∀ i, future (w i) := fun i => hz _ (z.get_mem i)
  have e : (z.map fun t => t.1 * T t.2).sum = ∑ i, c i * T (w i) := by
    conv => lhs; rw [← List.ofFn_get z,List.map_ofFn,List.sum_ofFn]
    rfl
  have r := H.2.2 _ w p c
  have a : ‖form T θ w c‖ = (form T θ w c).re := by
    have h : form T θ w c = ((form T θ w c).re : ℂ) :=
      Complex.ext rfl r.2
    exact (congrArg (fun x : ℂ => ‖x‖) h).trans (by rw [Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg r.1])
  rw [e]
  exact Real.le_sqrt_of_sq_le (a ▸ vacuum_bound H p c)

def error (x : α × Test) (E : SumOf α) (u : Word α) : SumOf α :=
  (1,x :: u) :: E.map (fun t => (-t.1,t.2 ++ u))

theorem one_error (H : OS T θ) {x : α × Test} {E : SumOf α} {u : Word α}
    (a : future (x :: u)) (b : ∀ t ∈ E, future (t.2 ++ u)) :
    ‖T (x :: u) - (E.map (fun t => t.1 * T (t.2 ++ u))).sum‖ ≤
      osNorm T θ (error x E u) := by
  have r : ∀ z ∈ error x E u, future z.2 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact a
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact b _ ht
  have neg : (E.map (fun t => -(t.1 * T (t.2 ++ u)))).sum =
      -(E.map (fun t => t.1 * T (t.2 ++ u))).sum := by
    clear r b
    induction E with
    | nil => simp
    | cons t E ih => simp [ih,add_comm]
  have k := norm_controls H r
  simpa only [error,List.map_cons,List.sum_cons,one_mul,List.map_map,
    Function.comp_def,neg_mul,neg,sub_eq_add_neg] using k

end
end TargetGenerationWords

#print axioms TargetGenerationWords.SumOf
#print axioms TargetGenerationWords.osNorm
#print axioms TargetGenerationWords.norm_controls
#print axioms TargetGenerationWords.error
#print axioms TargetGenerationWords.one_error
