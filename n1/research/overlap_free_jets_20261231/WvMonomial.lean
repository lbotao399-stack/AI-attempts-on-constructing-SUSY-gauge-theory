import WvBases

/-!
# All allowed Weyl monomials from exactly the prescribed number of derivatives
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def block (v : Fin 2 → Spin) (k : Fin 2 → ℕ) : Spin := ∏ i, v i ^ k i

theorem peel (v : Fin 2 → Spin) (k : Fin 2 → ℕ) (n : ℕ) (h : ∑ i, k i = n + 1) :
    ∃ (j : Fin 2) (l : Fin 2 → ℕ), (∑ i, l i) = n ∧ block v k = v j * block v l := by
  rw [Fin.sum_univ_two] at h
  rcases Nat.eq_zero_or_pos (k 0) with z|z
  · refine ⟨1,![0,n],by simp [Fin.sum_univ_two],?_⟩
    simp [block,Fin.prod_univ_two,z,show k 1 = n + 1 by omega,pow_succ']
  · refine ⟨0,![k 0 - 1,k 1],?_,?_⟩
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      omega
    simp only [block,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,← mul_assoc,
      ← pow_succ',Nat.sub_add_cancel z]

theorem block_zero (v : Fin 2 → Spin) (k : Fin 2 → ℕ) (h : ∑ i, k i = 0) :
    block v k = 1 := by
  rw [Fin.sum_univ_two] at h
  simp [block,Fin.prod_univ_two,show k 0 = 0 by omega,show k 1 = 0 by omega]

theorem block_one (v : Fin 2 → Spin) (k : Fin 2 → ℕ) (h : ∑ i, k i = 1) :
    ∃ i, block v k = v i := by
  obtain ⟨i,l,hl,e⟩ := peel v k 0 h
  exact ⟨i,by rw [e,block_zero _ _ hl,mul_one]⟩

theorem block_two (v : Fin 2 → Spin) (k : Fin 2 → ℕ) (h : ∑ i, k i = 2) :
    ∃ i j, block v k = v i * v j := by
  obtain ⟨i,l,hl,e⟩ := peel v k 1 h
  obtain ⟨j,hj⟩ := block_one _ _ hl
  exact ⟨i,j,by rw [e,hj]⟩

def side (d : Bool) (x : Spin) : Weyl := if d then (0,x) else (x,0)

theorem mono_generated (d e : Bool) (r : ℕ) (k l : Fin 2 → ℕ)
    (hk : ∑ i, k i = r + if d then 0 else if e then 2 else 1)
    (hl : ∑ i, l i = r + if d then (if e then 2 else 1) else 0) :
    side d (block μ k * block μb l) ∈ generated e r := by
  induction r generalizing k l with
  | zero =>
    cases d <;> cases e <;> simp only [Bool.false_eq_true,↓reduceIte,zero_add] at hk hl
    · obtain ⟨i,a⟩ := block_one μ k hk
      rw [a,block_zero _ _ hl,mul_one];exact (generated_odd i).1
    · obtain ⟨i,j,a⟩ := block_two μ k hk
      rw [a,block_zero _ _ hl,mul_one];exact (generated_even i j).1
    · obtain ⟨i,a⟩ := block_one μb l hl
      rw [a,block_zero _ _ hk,one_mul];exact (generated_odd i).2
    · obtain ⟨i,j,a⟩ := block_two μb l hl
      rw [a,block_zero _ _ hk,one_mul];exact (generated_even i j).2
  | succ r ih =>
    rw [Nat.succ_add] at hk hl
    obtain ⟨i,k',a,b⟩ := peel μ k _ hk
    obtain ⟨j,l',c,f⟩ := peel μb l _ hl
    have g := generated_pair (ih k' l' a c) i j
    rw [b,f,mul_mul_mul_comm]
    have eq : ∀ x y, multiply x (side d y) = side d (x*y) := by
      intro x y;cases d <;> simp [multiply,side]
    rwa [eq] at g

#print axioms LinearJets.block
#print axioms LinearJets.peel
#print axioms LinearJets.block_zero
#print axioms LinearJets.block_one
#print axioms LinearJets.block_two
#print axioms LinearJets.side
#print axioms LinearJets.mono_generated
end LinearJets
