import TotalJets.Leibniz

/-! # Deletion of covariant derivatives on gluinos -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag
open LatticeGap.Smooth
variable {ds : List (Fin 4)} {a : Fin 3} {α : Fin 4} {m k : ℕ}
variable {Φ : Smooth} {x y : R4} {w v : R4 → Fin 3 → ℂ}

/-! Remove one occurrence in all possible positions with multiplicity. -/

def spots (μ : Fin 4) (ds : List (Fin 4)) : Finset ℕ :=
  (Finset.range ds.length).filter fun i => ds[i]? = some μ

def omitOne {Y : Type*} [AddCommMonoid Y] (μ : Fin 4) (ds : List (Fin 4))
    (f : List (Fin 4) → Y) : Y :=
  ∑ i ∈ spots μ ds, f (ds.eraseIdx i)

theorem omit_nil {Y : Type*} [AddCommMonoid Y] (μ : Fin 4) (f : List (Fin 4) → Y) :
    omitOne μ [] f = 0 := by simp [omitOne,spots]

theorem omit_cons {Y : Type*} [AddCommMonoid Y] (μ ν : Fin 4)
    (ds : List (Fin 4)) (f : List (Fin 4) → Y) :
    omitOne μ (ν::ds) f = omitOne μ ds (fun l => f (ν::l)) +
      if ν = μ then f ds else 0 := by
  simp only [omitOne,spots,Finset.sum_filter,List.length_cons]
  rw [Finset.sum_range_succ']
  simp only [List.getElem?_cons_succ,List.eraseIdx_cons_succ,List.getElem?_cons_zero,
    Option.some.injEq,List.eraseIdx_zero,List.tail_cons]

def peel (μ : Fin 4) : Factor → Raw
  | (.curv _ _ _, _) => 0
  | (.gluino ds α, a) => omitOne μ ds (fun l => FreeAlgebra.ι ℂ (.gluino l α,a))

def lower (μ : Fin 4) : Module.End ℂ Raw := extend (peel μ)

def count (p : Factor) : ℕ := if Exchange.isGluino p then 1 else 0

def number : Module.End ℂ Raw :=
  extend (fun p => (count p : ℂ) • FreeAlgebra.ι ℂ p)

theorem count_curv (ds : List (Fin 4)) (μ ν : Fin 4) (a : Fin 3) :
    count (.curv ds μ ν,a) = 0 := rfl

theorem count_gluino (ds : List (Fin 4)) (α : Fin 4) (a : Fin 3) :
    count (.gluino ds α,a) = 1 := rfl

theorem peel_der (μ ν : Fin 4) (p : Factor) :
    peel μ (prolong ν p) = total ν (peel μ p) +
      if ν = μ then (count p : ℂ) • FreeAlgebra.ι ℂ p else 0 := by
  obtain ⟨_ | _, a⟩ := p
  · simp only [prolong,Letter.der,peel,map_zero,count_curv,Nat.cast_zero,zero_smul,
      ite_self,add_zero]
  simp only [prolong,Letter.der,peel,omit_cons,count_gluino,Nat.cast_one,one_smul]
  simp only [omitOne,map_sum,total_generator]
  rfl

/-! The gluino number is the central term in the derivative commutator. -/

theorem count_prolong (ν : Fin 4) (p : Factor) : count (prolong ν p) = count p := by
  obtain ⟨_ | _, a⟩ := p <;> rfl

theorem number_letter (p : Factor) :
    number (FreeAlgebra.ι ℂ p) = (count p : ℂ) • FreeAlgebra.ι ℂ p :=
  extend_generator _ p

theorem number_mul (P Q : Raw) :
    number (P * Q) = number P * Q + P * number Q := extend_mul _ _ _

theorem lower_letter (μ : Fin 4) (p : Factor) :
    lower μ (FreeAlgebra.ι ℂ p) = peel μ p := extend_generator _ _

theorem lower_mul (μ : Fin 4) (P Q : Raw) :
    lower μ (P * Q) = lower μ P * Q + P * lower μ Q := extend_mul _ _ _

theorem number_peel (μ : Fin 4) (p : Factor) :
    number (peel μ p) = (count p : ℂ) • peel μ p := by
  obtain ⟨_ | _, a⟩ := p
  · rw [peel, map_zero, smul_zero]
  simp only [peel, omitOne, map_sum, number_letter, count_gluino, Nat.cast_one, one_smul]

theorem number_total (ν : Fin 4) (P : Raw) :
    number (total ν P) = total ν (number P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [total,number,extend_scalar,map_zero]
  | grade1 p => rw [total_generator,number_letter,number_letter,count_prolong,map_smul,total_generator]
  | mul P Q d d' =>
    simp only [number_mul,total_mul,map_add,d,d']
    abel
  | add P Q d d' => simp only [map_add,d,d']

theorem number_lower (μ : Fin 4) (P : Raw) :
    number (lower μ P) = lower μ (number P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [lower,number,extend_scalar,map_zero]
  | grade1 p => rw [lower_letter,number_peel,number_letter,map_smul,lower_letter]
  | mul P Q d d' =>
    simp only [number_mul,lower_mul,map_add,d,d']
    abel
  | add P Q d d' => simp only [map_add,d,d']

theorem lower_total (μ ν : Fin 4) (P : Raw) :
    lower μ (total ν P) = total ν (lower μ P) + if ν = μ then number P else 0 := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp [lower,total,number,extend_scalar]
  | grade1 p => rw [total_generator,lower_letter,peel_der,lower_letter,number_letter]
  | mul P Q d d' =>
    simp only [total_mul,lower_mul,number_mul,map_add,d,d']
    split <;> simp only [add_mul,mul_add,zero_mul,mul_zero] <;> abel
  | add P Q d d' =>
    simp only [map_add,d,d']
    split <;> abel

/-! One derivative fewer, still a positive-weight invariant polynomial. -/

theorem factor_price (p : Factor) : 3 ≤ p.1.weight := by
  obtain ⟨_ | _, a⟩ := p <;> simp [Letter.weight]
  omega

theorem cons_price (p : Factor) (l : List Factor) :
    wordWeight (p::l) = p.1.weight + wordWeight l := by simp [wordWeight]

theorem nonempty_price {l : List Factor} (h : l ≠ []) : 3 ≤ wordWeight l := by
  cases l with
  | nil => contradiction
  | cons p l => rw [cons_price]; exact (factor_price p).trans (Nat.le_add_right _ _)

theorem raw_small (h : P ∈ rawDim n) (hn : n < 3) : P = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,hw,-⟩ := h
    exact (not_le.mpr hn ((nonempty_price hl).trans hw)).elim
  | zero => rfl
  | add _ _ _ _ a b => rw [a,b,add_zero]
  | smul c _ _ a => rw [a,smul_zero]

theorem peel_append (μ : Fin 4) (p : Factor) (l : List Factor) :
    peel μ p * word l ∈ rawDim (wordWeight (p::l) - 2) := by
  obtain ⟨_ | _, a⟩ := p
  · rw [peel,zero_mul]
    exact zero_mem _
  rename_i ds α
  rw [peel,omitOne,Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  rw [← word_cons]
  refine Submodule.subset_span ⟨_,List.cons_ne_nil _ _,?_,rfl⟩
  simp only [cons_price,Letter.weight,List.length_eraseIdx_of_lt h]
  omega

theorem lower_word (μ : Fin 4) (l : List Factor) :
    lower μ (word l) ∈ rawDim (wordWeight l - 2) := by
  induction l with
  | nil => rw [word_nil,lower,extend_one]; exact zero_mem _
  | cons p l ih =>
    rw [word_cons,lower_mul,lower_letter]
    refine add_mem (peel_append μ p l) ?_
    by_cases h : l = []
    · rw [h,word_nil,lower,extend_one,mul_zero]
      exact zero_mem _
    have hw := nonempty_price h
    rw [cons_price, Nat.add_sub_assoc (by omega : 2 ≤ wordWeight l)]
    exact prepend_raw p ih

theorem lower_raw (μ : Fin 4) (h : P ∈ rawDim n) :
    lower μ P ∈ rawDim (n - 2) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,-,hw,rfl⟩ := h
    exact rawDim_mono (Nat.sub_le_sub_right hw 2) (lower_word μ l)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

/-! Deleting derivative positions does not act on color indices. -/

theorem lower_turn (μ : Fin 4) (u : SU2) (P : Raw) :
    lower μ (turn u P) = turn u (lower μ P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes,lower,extend_scalar,map_zero]
  | grade1 p =>
    rw [turn_ι, map_sum, lower_letter]
    obtain ⟨_ | _, a⟩ := p
    · simp only [map_smul,lower_letter,peel,smul_zero,Finset.sum_const_zero,map_zero]
    simp only [map_smul,lower_letter,peel,omitOne,Finset.smul_sum,map_sum,turn_ι]
    exact Finset.sum_comm
  | mul P Q h h' => simp only [map_mul,lower_mul,h,h',map_add]
  | add P Q h h' => simp only [map_add,h,h']

theorem lower_poly (μ : Fin 4) (h : P ∈ polyDim n) :
    lower μ P ∈ polyDim (n-2) :=
  ⟨lower_raw μ h.1, fun u => by rw [← lower_turn,h.2]⟩

theorem number_poly (h : P ∈ polyDim n) : number P ∈ polyDim n := by
  have e := lower_total 0 0 P
  rw [if_pos rfl] at e
  rw [eq_sub_of_add_eq' e.symm]
  refine sub_mem ?_ ?_
  · simpa only [Nat.add_sub_cancel] using lower_poly 0 (total_poly 0 h)
  by_cases hn : 2 ≤ n
  · simpa only [Nat.sub_add_cancel hn] using total_poly 0 (lower_poly 0 h)
  rw [raw_small h.1 (by omega), map_zero, map_zero]
  exact zero_mem _

#print axioms TotalJets.spots
#print axioms TotalJets.omitOne
#print axioms TotalJets.omit_nil
#print axioms TotalJets.omit_cons
#print axioms TotalJets.peel
#print axioms TotalJets.lower
#print axioms TotalJets.count
#print axioms TotalJets.number
#print axioms TotalJets.count_curv
#print axioms TotalJets.count_gluino
#print axioms TotalJets.peel_der
#print axioms TotalJets.count_prolong
#print axioms TotalJets.number_letter
#print axioms TotalJets.number_mul
#print axioms TotalJets.lower_letter
#print axioms TotalJets.lower_mul
#print axioms TotalJets.number_peel
#print axioms TotalJets.number_total
#print axioms TotalJets.number_lower
#print axioms TotalJets.lower_total
#print axioms TotalJets.factor_price
#print axioms TotalJets.cons_price
#print axioms TotalJets.nonempty_price
#print axioms TotalJets.raw_small
#print axioms TotalJets.peel_append
#print axioms TotalJets.lower_word
#print axioms TotalJets.lower_raw
#print axioms TotalJets.lower_turn
#print axioms TotalJets.lower_poly
#print axioms TotalJets.number_poly

end TotalJets
end
