import Guarded.Plateaus

/-! In held variables the argument map need only be continuous at the evaluation point for the support assertion. No derivative of a hard test enters the proof. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {ι χ J : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    {R A B : ℝ} (j : J) (z : ι → ℝ)

open Filter Topology
variable {T Seed E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [DecidableEq J]
    (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    (p : picks g) (Z : E → ι → ℝ) (x : E) (continuous : ContinuousAt Z x)
    {D : ℝ} (pos : 0 < R) (small : R < D)
    (inner : J → E → ℝ) (f : E → M)

omit [Fintype ι] [NormedSpace ℝ E] in
include continuous pos small in
theorem local_zero (member : j ∈ edges g p) (no : ¬ large coord R (Z x) j) :
    (fun y => part blocked g inner (fun u v => radial coord R D u (Z v)) y (f y) p)
      =ᶠ[𝓝 x] fun _ => (0 : M) := by
  have h : Continuous (fun z : ι → ℝ => ∑ i : χ, (z (coord (j,i)))^2) :=
    continuous_finsetSum _ fun _ _ => (continuous_apply _).pow _
  have d : ContinuousAt (fun y => ∑ i : χ, (Z y (coord (j,i)))^2) x :=
    h.continuousAt.comp continuous
  filter_upwards [d.eventually_lt (continuousAt_const (y := R^2)) (lt_of_not_ge no)] with y hy
  have zero : weight blocked g inner (fun u v => radial coord R D u (Z v)) y p = 0 := by
    by_contra hn
    exact hy.not_ge (simultaneous blocked g inner (fun u v => radial coord R D u (Z v)) y
      (E := large coord R (Z y)) (fun u => no_event coord u (Z y) pos small) p hn j member)
  exact (congrArg (· • f y) zero).trans (zero_smul _ _)

omit [Fintype ι] in
include continuous pos small in
theorem derivative_support (k : ℕ) (nz : iteratedFDeriv ℝ k
    (fun y => part blocked g inner (fun u v => radial coord R D u (Z v)) y (f y) p) x ≠ 0) :
    ∀ j ∈ edges g p, large coord R (Z x) j := by
  intro u hu
  by_contra no
  have eq := local_zero coord u blocked g p Z x continuous pos small inner f hu no
  apply nz
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero]
  rfl

end
end XuGap.Guarded
#print axioms XuGap.Guarded.local_zero
#print axioms XuGap.Guarded.derivative_support
