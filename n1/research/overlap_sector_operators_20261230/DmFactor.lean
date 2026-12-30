import WtEnd

/-!
# Factor through a dense map, including its null space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {V : Type} [AddCommMonoid V] [Module ℂ V]
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
theorem factor (e : V →ₗ[ℂ] H) (d : DenseRange e) (f : V →ₗ[ℂ] K)
    {r : ℝ} (p : 0 ≤ r) (b : ∀ v, ‖f v‖ ≤ r * ‖e v‖) :
    ∃ B : H →L[ℂ] K, ‖B‖ ≤ r ∧ ∀ v, B (e v) = f v := by
  have eq {x y} (h : e x = e y) : f x = f y := by
    have a := b (x + (-1 : ℂ) • y)
    rw [map_add,map_smul,map_add,map_smul,neg_one_smul,neg_one_smul,← sub_eq_add_neg,
      h,add_neg_cancel,norm_zero,mul_zero] at a
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
  let M := LinearMap.range e
  let g : M → V := fun x => x.property.choose
  have ge (x : M) : e (g x) = x.val := x.property.choose_spec
  let u : M →ₗ[ℂ] K := {
    toFun := fun x => f (g x)
    map_add' := by
      intro x y
      rw [← map_add]
      exact eq (by rw [map_add,ge,ge,ge];rfl)
    map_smul' := by
      intro c x
      change f (g _) = c • f (g x)
      rw [← map_smul]
      exact eq (by rw [map_smul,ge,ge];rfl) }
  have ud (x : M) : ‖u x‖ ≤ r * ‖x‖ := by
    have a := b (g x)
    rw [ge] at a
    exact a
  have de : DenseRange M.subtypeL := by
    intro y
    refine closure_mono ?_ (d y)
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨e x,x,rfl⟩,rfl⟩
  have iso : Isometry M.subtypeL := AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)
  let w := u.mkContinuous r ud
  let B := w.extend M.subtypeL de iso.isUniformInducing
  have act : ∀ v, B (e v) = f v := by
    intro v
    let x : M := ⟨e v,v,rfl⟩
    exact (w.extend_eq M.subtypeL de iso.isUniformInducing x).trans (eq (ge x))
  refine ⟨B,ContinuousLinearMap.opNorm_le_bound _ p ?_,act⟩
  intro y
  exact d.induction_on (p := fun z => ‖B z‖ ≤ r * ‖z‖) y
    (isClosed_le (by fun_prop) (by fun_prop)) (fun v => by change ‖B (e v)‖ ≤ _; rw [act]; exact b v)

#print axioms DominatedState.factor
end DominatedState
