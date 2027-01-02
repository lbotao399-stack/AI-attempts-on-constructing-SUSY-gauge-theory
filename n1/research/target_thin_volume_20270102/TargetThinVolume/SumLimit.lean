import TargetThinVolume.Numerator

/-! Cutoff convergence of the original polynomial on one fixed torus follows word by word. No interchange of the two limits or uniform cutoff assumption is used. -/

namespace TargetThinVolume
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
theorem sum_limit {V : Type} (D : SumOf V) {F : ℕ → Word V → ℂ} {W : Word V → ℂ}
    (l : ∀ t ∈ D, Tendsto (fun n => F n t.2) atTop (𝓝 (W t.2))) :
    Tendsto (fun n => applySum (F n) D) atTop (𝓝 (applySum W D)) := by
  induction D with
  | nil => simp [applySum]
  | cons t D ih =>
    exact ((l t (List.mem_cons_self ..)).const_mul t.1).add
      (ih (fun s hs => l s (List.mem_cons_of_mem _ hs)))

theorem cutoff {S : ℕ → Word X.R → ℂ} (h : X.CutoffLimit c β φ S) (m : ℕ)
    (D : SumOf X.R) (a : ∀ t ∈ D, Separate (p m) t.2) :
    Tendsto (fun n => integral X c β m (φ n) D / vacuum (N m (φ n)) (β m (φ n)) c)
      atTop (𝓝 (applySum (S m) D)) := by
  simp only [one_Z]
  exact sum_limit (F := fun n => X.value c β m (φ n)) D (fun t z => h m _ (a t z))

theorem empty_integral (X : RawArray p N Z) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (m n : ℕ) :
    integral X c β m n [(1,[])] = vacuum (N m n) (β m n) c := by
  have e : insertion X m n [] = fun _ => 1 := by funext U; simp [insertion]
  simp [integral,e,vacuum]

end
end TargetThinVolume

#print axioms TargetThinVolume.sum_limit
#print axioms TargetThinVolume.cutoff
#print axioms TargetThinVolume.empty_integral
