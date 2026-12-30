import MassLift.Exterior

/-! The single constant test determines every mixed Berezin insertion. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped ContDiff
open LatticeGap LatticeDag
open XuGap.ActualFiniteSU2OverlapU01
attribute [local instance] two_sided
variable {n : ℕ} [NeZero n]

theorem factorization (Φ : Raw →ₐ[ℂ] Obs n) (hΦ : OddValues Φ)
    {P : Raw} (hp : P ∈ polyDim 6) :
    evaluateAt Φ hΦ (frozen.value P) = project n (Φ P) :=
  agree ((evaluateAt Φ hΦ).comp frozen.value) ((project n).comp Φ)
    (evaluate_spin Φ hΦ) hp

theorem replace_at (Φ : Raw →ₐ[ℂ] Obs n) (hΦ : OddValues Φ) {P Q : Raw}
    (hp : P ∈ polyDim 6) (hq : Q ∈ polyDim 6) (e : frozen.value P = frozen.value Q) :
    Φ P - Φ Q ∈ Exchange.null n := by
  apply project_zero.1
  rw [map_sub, ← factorization Φ hΦ hp, ← factorization Φ hΦ hq, e, sub_self]

/-- No choice of representative of the free Grassmann polynomial
has an effect, even in the presence of other noncommuting insertions. -/
theorem replacement (a : ℝ) (U : Config n) (x : Site n) {P Q : Raw}
    (hp : P ∈ polyDim 6) (hq : Q ∈ polyDim 6) (e : frozen.value P = frozen.value Q) :
    polyAt a U x P - polyAt a U x Q ∈ Exchange.null n :=
  replace_at (polyAt a U x) (fun α b => Exchange.polyAt_par (odd_letter α b) a U x) hp hq e

theorem free_test {P Q : Raw}
    (h : ∀ Φ : Smooth, Φ.Free → Φ.value P = Φ.value Q) :
    frozen.value P = frozen.value Q :=
  h frozen frozen_free

theorem class_test {P Q : Raw} (h : classicalZero.mkQ P = classicalZero.mkQ Q) :
    frozen.value P = frozen.value Q := by
  have e := congrArg frozen.eval h
  change frozen.eval (classicalZero.mkQ _) = frozen.eval (classicalZero.mkQ _) at e
  simp only [Smooth.eval, Submodule.mkQ_apply, Submodule.liftQ_apply] at e
  exact e

theorem inside (a : ℝ) (U : Config n) (x : Site n) {P Q : Raw}
    (hp : P ∈ polyDim 6) (hq : Q ∈ polyDim 6) (e : frozen.value P = frozen.value Q)
    (M : Op n) (A B : Obs n) :
    Exchange.berezinOf M (A * polyAt a U x P * B) =
      Exchange.berezinOf M (A * polyAt a U x Q * B) := by
  have h := replacement a U x hp hq e M A B
  rwa [mul_sub, sub_mul, map_sub, sub_eq_zero] at h

theorem low_zero {r : ℕ} (hr : r ≤ 5) {P : Raw} (hp : P ∈ polyDim r) : P = 0 := by
  have h : P ∈ polyDim 5 := LatticeGap.polyDim_mono hr hp
  rwa [polyDim_five, Submodule.mem_bot] at h

theorem no_derivatives {tr : Trajectory} (R : Renormalization tr)
    {V : Label} (hV : V ∈ Label.dim 6) (i N : ℕ) (γ : List (Fin 4)) (hγ : γ ≠ []) :
    R.ren i N V γ = 0 := by
  apply low_zero _ (R.ren_dim i N 6 V hV γ)
  have h : 0 < γ.length := List.length_pos_iff.2 hγ
  omega

theorem one_term {tr : Trajectory} (R : Renormalization tr)
    {V : Label} (hV : V ∈ Label.dim 6) (i N : ℕ) :
    R.ren i N V = Finsupp.single [] (R.ren i N V []) := by
  ext γ
  by_cases e : γ = []
  · subst γ
    rw [Finsupp.single_eq_same]
  · rw [no_derivatives R hV _ _ γ e, Finsupp.single_eq_of_ne (Ne.symm e)]

#print axioms MassLift.factorization
#print axioms MassLift.replace_at
#print axioms MassLift.replacement
#print axioms MassLift.free_test
#print axioms MassLift.class_test
#print axioms MassLift.inside
#print axioms MassLift.low_zero
#print axioms MassLift.no_derivatives
#print axioms MassLift.one_term

end MassLift
end
