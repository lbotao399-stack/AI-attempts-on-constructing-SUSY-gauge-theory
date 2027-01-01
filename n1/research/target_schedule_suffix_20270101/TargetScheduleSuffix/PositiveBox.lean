import TargetScheduleSuffix.Loop

/-! A second proof of weak coupling from the trial domain alone. Positivity is required before solving, at one terminal slot, and the sum of one-loop coefficients is not needed here. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)

def nonnegativeCell : Prop := ∀ z ∈ cell A (Fin.last n), 0 ≤ z.re

theorem center_lower (hp : nonnegativeCell A) :
    A.r n ≤ (center A (Fin.last n)).re := by
  let z := center A (Fin.last n) - (A.r n : ℂ)
  have p := A.price.pos n
  have m : z ∈ cell A (Fin.last n) := by
    change ‖z - center A (Fin.last n)‖ < 3 * A.r n
    rw [show z - center A (Fin.last n) = -(A.r n : ℂ) by dsimp [z];abel,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    linarith
  exact sub_nonneg.mp (by simpa [z] using hp z m)

theorem from_trial (hp : nonnegativeCell A) {δ : ℝ} (h : domain A δ) :
    3 / 4 * A.r n + δ ≤ (terminal A δ).re := by
  linarith [center_lower A hp,lower A h]

variable {P : Schedules} (H : Registered P)

def terminalMesh : Prop :=
  ∀ i, ∃ x d : ℝ, 0 < d ∧
    ∀ᶠ N in atTop,
      radius (x + gauge ((P.n 0 i N : ℝ) / d)) ≤ (H.run 0 i N).r N ∧
      nonnegativeCell (H.run 0 i N)

theorem uniform_weak (lo : 0 ≤ P.lo) (mesh : terminalMesh H) (i : ℕ) (w : ℝ) :
    ∀ᶠ N in atTop, ∀ δ ∈ Icc P.lo P.hi, w ≤ (P.b 0 i N δ).re := by
  obtain ⟨x,d,p,v⟩ := mesh i
  have u := (radius_top.comp (growth ((P.sites i).atTop_div_const p) x)).eventually
    (eventually_ge_atTop ((w+2*H.κ)*4/3))
  filter_upwards [v,u] with N e a
  intro δ h
  have q := a.trans e.1
  have f := from_trial _ e.2 (read_domain H lo h 0 i N)
  rw [H.io _ _ _ _ h]
  linarith [h.1]

theorem weak_of_cells (lo : 0 ≤ P.lo) (mesh : terminalMesh H) :
    ∀ i, ∀ δ ∈ Icc P.lo P.hi, Tendsto (fun N => (P.b 0 i N δ).re) atTop atTop := by
  intro i δ h
  exact tendsto_atTop.mpr fun w => (uniform_weak H lo mesh i w).mono fun _ e => e δ h

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.nonnegativeCell
#print axioms TargetScheduleSuffix.center_lower
#print axioms TargetScheduleSuffix.from_trial
#print axioms TargetScheduleSuffix.terminalMesh
#print axioms TargetScheduleSuffix.uniform_weak
#print axioms TargetScheduleSuffix.weak_of_cells
