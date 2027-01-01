import TargetScheduleSuffix.Monotone

/-! An exact inverse on the required collar. The overlap condition is checked only at its preimage. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))
variable {l h C : ℝ}

def offset (C : ℝ) : Prop :=
  toll (n:=n) (K:=K) B ≤ drift A B ∧ drift A B + toll (n:=n) (K:=K) B ≤ C

theorem preimage (hl : 0 ≤ l) (hb : h ≤ B.r 0 / 8) (p : offset A B C)
    (hc : 0 ≤ C) {δ : ℝ} (d : δ ∈ Icc (l+C) h) :
    ∃! t, t ∈ Icc (δ-C) δ ∧ changeAt A B t = δ := by
  have left : l ≤ δ-C := by linarith [d.1]
  have right : δ ≤ h := d.2
  have ord : δ-C ≤ δ := by linarith
  have sub : Icc (δ-C) δ ⊆ Icc l h := Icc_subset_Icc left right
  have a := (exact_bounds A B (real_domain B hl hb (sub (left_mem_Icc.mpr ord)))).2
  have b := (exact_bounds A B (real_domain B hl hb (sub (right_mem_Icc.mpr ord)))).1
  obtain ⟨s,e⟩ := shift_order A B hl hb
  have hδ : δ ∈ Icc (changeAt A B (δ-C)) (changeAt A B δ) :=
    ⟨by linarith [p.2],by linarith [p.1]⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc ord (e.mono sub) hδ
  exact ⟨t,⟨ht,eq⟩,fun y hy => s.injOn (sub hy.1) (sub ht) (hy.2.trans eq.symm)⟩

theorem shift (r : Relates A B) (hl : 0 ≤ l)
    (ha : h ≤ A.r 0 / 8) (hb : h ≤ B.r 0 / 8) (g : cover A B h)
    (p : offset A B C) (hc : 0 ≤ C) {δ : ℝ} (d : δ ∈ Icc (l+C) h) :
    ∃ t ∈ Icc (δ-C) δ, t ∈ Icc l h ∧ changeAt A B t = δ ∧
      tail K (fit B t) = fit A δ ∧ terminal A δ = terminal B t := by
  obtain ⟨t,⟨ht,e⟩,_⟩ := preimage A B hl hb p hc d
  have lt : t ∈ Icc l h := ⟨by linarith [ht.1,d.1],ht.2.trans d.2⟩
  have dt := real_domain B hl hb lt
  have da : domain A (changeAt A B t) := by
    rw [e]
    exact real_domain A hl ha ⟨by linarith [d.1],d.2⟩
  have b := admits A B g (by rw [abs_of_nonneg (hl.trans lt.1)];exact lt.2) dt
  exact ⟨t,ht,lt,e,by rw [← e];exact along A B r dt b da,
    by rw [← e];exact terminal_eq A B r dt b da⟩

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.offset
#print axioms TargetScheduleSuffix.preimage
#print axioms TargetScheduleSuffix.shift
