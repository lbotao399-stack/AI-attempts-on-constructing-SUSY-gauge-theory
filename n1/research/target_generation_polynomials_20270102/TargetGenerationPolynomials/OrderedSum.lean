import TargetGenerationPolynomials.Physical

/-! The scalar sum test needs the original order of limits and only eventual inner convergence. It includes the empty list and repeated words. -/

namespace TargetGenerationPolynomials
noncomputable section
open Filter Topology TargetGenerationWords
variable {I : Type} {a : I → ℕ → ℕ → ℝ} {v : I → ℝ} {L : List I} {B : ℝ}
def converges (z : ℕ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 r) ∧ ∀ᶠ m in atTop, Tendsto (z m) atTop (𝓝 (t m))

def small (z : ℕ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ η > 0, ∃ᶠ m in atTop, ∃ᶠ n in atTop, z m n ≤ B + η

theorem small_iff {z : ℕ → ℕ → ℝ} {r : ℝ} (h : converges z r) :
    small z B ↔ r ≤ B := by
  obtain ⟨t,outer,inner⟩ := h
  simpa only [small,observed,List.forall_mem_singleton] using
    (nested (L := [()]) (a := fun _ => z) (t := fun _ => t) (v := fun _ => r)
      (B := B) (fun _ _ => outer) (fun _ _ => inner))

def total (L : List I) (a : I → ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  (L.map fun i => a i m n).sum

theorem total_limit (h : ∀ i ∈ L, converges (a i) (v i)) :
    converges (total L a) (L.map v).sum := by
  induction L with
  | nil => exact ⟨fun _ => 0, tendsto_const_nhds,.of_forall fun _ => tendsto_const_nhds⟩
  | cons i R ih =>
    obtain ⟨s,ps,qs⟩ := h i (List.mem_cons_self ..)
    obtain ⟨t,pt,qt⟩ := ih fun _ j => h _ (List.mem_cons_of_mem _ j)
    refine ⟨fun m => s m + t m,ps.add pt,?_⟩
    filter_upwards [qs,qt] with m u w
    exact u.add w

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.converges
#print axioms TargetGenerationPolynomials.small
#print axioms TargetGenerationPolynomials.small_iff
#print axioms TargetGenerationPolynomials.total
#print axioms TargetGenerationPolynomials.total_limit
