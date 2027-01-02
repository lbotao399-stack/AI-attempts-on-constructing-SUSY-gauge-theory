import SignedRows.LongRows

/-! Partition the original paths by charged length below the cut. Above the cut the occurrence retains the complete path, even for coincident values. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω : Type} {α : ℝ} (A : Entry Ω α) (k : ℕ)

abbrev parts := Fin (k+1) ⊕ ↥(longClass A (k+1))

def group (p : A.Path) : parts A k :=
  if e : lengthClass A p < k+1 then Sum.inl ⟨_,e⟩ else Sum.inr ⟨p,le_of_not_gt e⟩

def partValue (x : Ω) : parts A k → ℂ :=
  Sum.elim (fun j => layer A x j.val) (fun p => A.value x p.val)

theorem short_fiber (j : Fin (k+1)) :
    (group A k) ⁻¹' {Sum.inl j} = (lengthClass A) ⁻¹' {j.val} := by
  ext p
  simp only [Set.mem_preimage,Set.mem_singleton_iff,group]
  split
  · simp [Fin.ext_iff]
  · rename_i he
    exact iff_of_false (by simp) (fun e => he (e.symm ▸ j.isLt))

theorem long_fiber (q : ↥(longClass A (k+1))) :
    (group A k) ⁻¹' {Sum.inr q} = {q.val} := by
  ext p
  simp only [Set.mem_preimage,Set.mem_singleton_iff,group]
  split
  · rename_i he
    exact iff_of_false (by simp) (fun e => (not_lt_of_ge q.property) (e ▸ he))
  · rw [Sum.inr.injEq,Subtype.ext_iff]

theorem parts_exact (ha : 0 ≤ α) (x : Ω) :
    HasSum (partValue A k x) (A.read x) := by
  classical
  have t := (A.summable ha x).hasSum.tsum_fiberwise (group A k)
  have eq : partValue A k x =
      fun j => ∑' p : ↥((group A k) ⁻¹' {j}), A.value x p.val := by
    funext j
    cases j with
    | inl j =>
      rw [short_fiber]
      rfl
    | inr p =>
      rw [long_fiber,tsum_subtype]
      simp [Set.indicator,partValue]
  rw [eq]
  exact t

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.parts
#print axioms XuGap.RetainedPaths.group
#print axioms XuGap.RetainedPaths.partValue
#print axioms XuGap.RetainedPaths.short_fiber
#print axioms XuGap.RetainedPaths.long_fiber
#print axioms XuGap.RetainedPaths.parts_exact
