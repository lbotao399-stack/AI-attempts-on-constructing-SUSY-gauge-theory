import PhysicalSector.LeadingJet
import LatticeGap.Checks.Dim

/-! Separate the raw words by length while keeping the original upper
bound on twice the dimension. The empty word is used only for induction. -/
noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

def wordBlock (n k : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {p | ∃ l : List Factor, wordWeight l ≤ n ∧ l.length = k ∧ p = word l}

theorem word_mem_block (l : List Factor) : word l ∈ wordBlock (wordWeight l) l.length :=
  Submodule.subset_span ⟨l, le_rfl, rfl, rfl⟩

theorem block_mono {n m k : ℕ} (hn : n ≤ m) : wordBlock n k ≤ wordBlock m k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,h,hk,rfl⟩
  exact Submodule.subset_span ⟨l,h.trans hn,hk,rfl⟩

theorem block_length (n k : ℕ) : wordBlock n k ≤ lengthSpace k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,_,h,rfl⟩
  exact Submodule.subset_span ⟨l,h,rfl⟩

theorem block_raw (n k : ℕ) (h : k ≠ 0) : wordBlock n k ≤ rawDim n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,h₁,h₂,rfl⟩
  exact Submodule.subset_span ⟨l,fun e => h (h₂.symm.trans (by rw [e]; rfl)),h₁,rfl⟩

theorem block_product {n k m j : ℕ} {x y : Raw} (hx : x ∈ wordBlock n k)
    (hy : y ∈ wordBlock m j) : x * y ∈ wordBlock (n+m) (k+j) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | smul _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | mem _ h =>
    obtain ⟨l,h₁,rfl,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    | mem _ e =>
      obtain ⟨r,h₂,rfl,rfl⟩ := e
      refine Submodule.subset_span ⟨l ++ r, ?_, List.length_append, ?_⟩
      · simpa only [wordWeight, List.map_append, List.sum_append] using Nat.add_le_add h₁ h₂
      simp [word]

theorem block_single (l : Letter) (a : Fin 3) :
    FreeAlgebra.ι ℂ (l,a) ∈ wordBlock l.weight 1 := by
  simpa [wordWeight, word] using word_mem_block [(l,a)]

theorem turn_word_block (u : SU2) (l : List Factor) :
    turn u (word l) ∈ wordBlock (wordWeight l) l.length := by
  induction l with
  | nil => simpa [word] using word_mem_block []
  | cons b l ih =>
    have a : turn u (FreeAlgebra.ι ℂ b) ∈ wordBlock b.1.weight 1 := by
      rw [turn, FreeAlgebra.lift_ι_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (block_single _ i)
    rw [show word (b::l) = FreeAlgebra.ι ℂ b * word l by simp [word], map_mul,
      List.length_cons, Nat.add_comm l.length 1]
    exact block_product a ih

theorem turn_block (u : SU2) {n k : ℕ} {p : Raw} (hp : p ∈ wordBlock n k) :
    turn u p ∈ wordBlock n k := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,e,rfl,rfl⟩ := h
    exact block_mono e (turn_word_block u l)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

#print axioms PhysicalSector.wordBlock
#print axioms PhysicalSector.word_mem_block
#print axioms PhysicalSector.block_mono
#print axioms PhysicalSector.block_length
#print axioms PhysicalSector.block_raw
#print axioms PhysicalSector.block_product
#print axioms PhysicalSector.block_single
#print axioms PhysicalSector.turn_word_block
#print axioms PhysicalSector.turn_block
end PhysicalSector
