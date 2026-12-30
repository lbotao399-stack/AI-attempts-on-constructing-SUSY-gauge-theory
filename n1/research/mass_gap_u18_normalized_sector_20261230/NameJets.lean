import PhysicalSector.PolarBases

/-! Generate each bidegree by removing a left and a right spinor until
one side has degree zero. No dimension cutoff enters the induction. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

def kindPair (k : Fin 4) (p : Spin) : Spin × Spin :=
  ![(p,0), (0,p), (p,0), (0,p)] k

def kindEven : Fin 4 → Bool := ![false, false, true, true]

theorem kind_multiply (k : Fin 4) (p r : Spin) :
    multiplyPair p (kindPair k r) = kindPair k (p*r) := by
  fin_cases k <;> simp [multiplyPair_apply, kindPair]

theorem remove_spinor (x : Fin 2 → Spin) (r s : ℕ) (h : r+s ≠ 0) :
    ∃ (i : Fin 2) (r' s' : ℕ), r+s = r'+s'+1 ∧
      x 0 ^ r * x 1 ^ s = x i * (x 0 ^ r' * x 1 ^ s') := by
  cases r with
  | zero =>
    cases s with
    | zero => contradiction
    | succ s => exact ⟨1,0,s,by omega,by simp [pow_succ']⟩
  | succ r => exact ⟨0,r,s,by omega,by rw [pow_succ', mul_assoc]⟩

set_option maxHeartbeats 900000 in
theorem kind_base (k : Fin 4) (r s t u : ℕ)
    (hg : (r:ℤ) + s - (t + (u:ℤ)) = ![1,-1,2,-2] k) (hb : r+s = 0 ∨ t+u = 0) :
    kindPair k (μ 0 ^ r * μ 1 ^ s * (μb 0 ^ t * μb 1 ^ u)) ∈
      polarImage (kindEven k) (r+s+(t+u)+2) := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hg
  · have ht : t = 0 := by omega
    have hu : u = 0 := by omega
    subst t u
    rcases (by omega : (r=1 ∧ s=0) ∨ (r=0 ∧ s=1)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [kindPair, kindEven] using (base_spin 0).1
    simpa [kindPair, kindEven] using (base_spin 1).1
  · have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst r s
    rcases (by omega : (t=1 ∧ u=0) ∨ (t=0 ∧ u=1)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [kindPair, kindEven] using (base_spin 0).2
    simpa [kindPair, kindEven] using (base_spin 1).2
  · have ht : t = 0 := by omega
    have hu : u = 0 := by omega
    subst t u
    rcases (by omega : (r=2 ∧ s=0) ∨ (r=1 ∧ s=1) ∨ (r=0 ∧ s=2)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [kindPair, kindEven, sq] using base_curvature_left 0 0
    · simpa [kindPair, kindEven] using base_curvature_left 0 1
    simpa [kindPair, kindEven, sq] using base_curvature_left 1 1
  have hr : r = 0 := by omega
  have hs : s = 0 := by omega
  subst r s
  rcases (by omega : (t=2 ∧ u=0) ∨ (t=1 ∧ u=1) ∨ (t=0 ∧ u=2)) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [kindPair, kindEven, sq] using base_curvature_right 0 0
  · simpa [kindPair, kindEven] using base_curvature_right 0 1
  simpa [kindPair, kindEven, sq] using base_curvature_right 1 1

theorem kind_monomial (k : Fin 4) (r s t u : ℕ)
    (hg : (r:ℤ) + s - (t + (u:ℤ)) = ![1,-1,2,-2] k) :
    kindPair k (μ 0 ^ r * μ 1 ^ s * (μb 0 ^ t * μb 1 ^ u)) ∈
      polarImage (kindEven k) (r+s+(t+u)+2) := by
  by_cases h : r+s = 0 ∨ t+u = 0
  · exact kind_base _ _ _ _ _ hg h
  obtain ⟨i,r',s',hs,es⟩ := remove_spinor μ r s (fun a => h (.inl a))
  obtain ⟨j,t',u',ht,et⟩ := remove_spinor μb t u (fun a => h (.inr a))
  have a := polar_raise (kind_monomial k r' s' t' u' (by omega)) i j
  rw [kind_multiply] at a
  rw [es, et, mul_mul_mul_comm (μ i), show r+s+(t+u)+2 = r'+s'+(t'+u')+2+2 by omega]
  exact a
termination_by r+s
decreasing_by omega

theorem name_pair (l : LatticeDag.RingSplit.FreeModel.Name) (h : l.Good) :
    kindPair l.1 l.poly ∈ polarImage (kindEven l.1) l.wt := by
  simp only [Name.Good, Fin.sum_univ_two] at h
  simp only [Name.poly, Name.wt, Fin.prod_univ_two, Fin.sum_univ_two]
  exact kind_monomial _ _ _ _ _ h

#print axioms PhysicalSector.kindPair
#print axioms PhysicalSector.kindEven
#print axioms PhysicalSector.kind_multiply
#print axioms PhysicalSector.remove_spinor
#print axioms PhysicalSector.kind_base
#print axioms PhysicalSector.kind_monomial
#print axioms PhysicalSector.name_pair
end PhysicalSector
