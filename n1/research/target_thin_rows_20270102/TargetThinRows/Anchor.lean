import TargetThinRows.Effective

/-! Exact transport in both directions and the characterization by the last reading. The reference level is numbered zero. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain
variable (t : Chain E A)

def ascend : ℕ → E ≃L[ℂ] E
  | 0 => ContinuousLinearEquiv.refl ℂ E
  | n+1 => (ascend n).trans (t.up n)

def down (r : ℕ) : ∀ k, A (r+k) →ₗ[ℂ] A r
  | 0 => LinearMap.id
  | k+1 => (down r k).comp (t.step (r+k))

def anchor : ∀ n, A n →ₗ[ℂ] A 0
  | 0 => LinearMap.id
  | n+1 => (anchor n).comp (t.step n)

theorem anchor_column (n : ℕ) (v : E) :
    t.anchor n (t.column n (t.ascend n v)) = t.column 0 v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change t.anchor n (t.step n (t.column (n+1) (t.up n (t.ascend n v)))) = _
    rw [intertwine, ih]

theorem anchor_error (n : ℕ) (x : A n) :
    t.read 0 (t.anchor n (t.error n x)) = 0 := by
  induction n with
  | zero => exact t.vanishes 0 x
  | succ n ih =>
    change t.read 0 (t.anchor n (t.step n (t.error (n+1) x))) = 0
    rw [descend_error]
    exact ih _

theorem formula (n : ℕ) (x : A n) :
    t.effective n x = t.ascend n (t.read 0 (t.anchor n x)) := by
  have h := t.anchor_error n x
  have f := t.anchor_column n ((t.ascend n).symm (t.effective n x))
  rw [ContinuousLinearEquiv.apply_symm_apply] at f
  rw [error, map_sub, map_sub, f, on_column, sub_eq_zero] at h
  rw [h, ContinuousLinearEquiv.apply_symm_apply]

theorem anchor_unique (n : ℕ) (x : A n) (v : E) :
    t.read 0 (t.anchor n (x - t.column n v)) = 0 ↔ v = t.effective n x := by
  have f := t.anchor_column n ((t.ascend n).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at f
  rw [map_sub, map_sub, f, on_column, sub_eq_zero, t.formula, eq_comm (a := t.read 0 _),
    ContinuousLinearEquiv.symm_apply_eq]

end Chain

end
end TargetThinRows

#print axioms TargetThinRows.Chain.ascend
#print axioms TargetThinRows.Chain.down
#print axioms TargetThinRows.Chain.anchor
#print axioms TargetThinRows.Chain.anchor_column
#print axioms TargetThinRows.Chain.anchor_error
#print axioms TargetThinRows.Chain.formula
#print axioms TargetThinRows.Chain.anchor_unique
