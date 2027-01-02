import Paper.FlatKernel
import Paper.Saturate

/-! # Eight generators at one site detect all flat zero modes

The order below keeps each color pair of the two chiral bilinears
together. The third color has no zero mode. -/

namespace Paper.FlatMode
open Matrix
noncomputable section
variable {N : ℕ+} (cut x : Lattice N)

/-- Spin and color of the two left pairs followed by the two right pairs. -/
def labels : Fin 8 → Fin 4 × Fin 3 :=
  ![(0,0),(1,0),(0,1),(1,1),(2,0),(3,0),(2,1),(3,1)]

lemma distinct : Function.Injective labels := by
  have e : ∀ i j, labels i = labels j → i = j := by decide
  exact fun i j => e i j

lemma covers : ∀ s a, a ≠ 2 → ∃ j, labels j = (s,a) := by decide
lemma transverse : ∀ j, (labels j).2 ≠ 2 := by decide

/-- The eight zero modes as columns. -/
def modes (N : ℕ+) : Matrix (Component N) (Fin 8) ℂ :=
  of fun p j => if p.2 = labels j then 1 else 0

/-- Evaluation on one site. -/
def read : Matrix (Fin 8) (Component N) ℂ :=
  of fun j p => if (x,labels j) = p then 1 else 0

lemma evaluate (v : Component N → ℂ) (j) : (read x *ᵥ v) j = v (x,labels j) := by
  simp [read,mulVec,dotProduct]

lemma inverse : read x * modes N = 1 := by
  ext i j
  change (read x *ᵥ (modes N).col j) i = _
  rw [evaluate]
  simp [Matrix.col,modes,Matrix.one_apply,distinct.eq_iff]

lemma annihilate : overlap cut (links cut) * modes N = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec,mulVec_single_one,zero_mulVec,kernel]
  refine ⟨fun y s => ?_,fun _ _ _ _ => rfl⟩
  have h : (s,(2:Fin 3)) ≠ labels j := fun e => transverse j (congrArg Prod.snd e.symm)
  simp [Matrix.col,modes,h]

theorem eight :
    berezinOn (gaussianOn (onSpin chargeConj * overlap cut (links cut)) *
      Berezin.insertion (fun j => (x,labels j))) ≠ 0 := by
  have count : Fintype.card (Component N) = (6 * Fintype.card (Lattice N) - 4)*2 + 8 := by
    have t : 0 < Fintype.card (Lattice N) := Fintype.card_pos
    change Fintype.card (Lattice N × Fin 4 × Fin 3) = _
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  apply Berezin.detects _ (charge_overlap cut _ (regular cut)) _ (fun i j h =>
    distinct (congrArg Prod.snd h)) count
  · intro v hv h
    have z : overlap cut (links cut) *ᵥ v = 0 := by
      apply mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr field_unit)
      rw [mulVec_mulVec,hv,mulVec_zero]
    obtain ⟨d,k⟩ := (kernel cut v).mp z
    funext ⟨y,s,a⟩
    by_cases ha : a = 2
    · subst a; exact d y s
    obtain ⟨j,e⟩ := covers s a ha
    rw [k y x,← e]
    exact h j
  intro w
  refine ⟨modes N *ᵥ w,?_,fun j => ?_⟩
  · rw [mulVec_mulVec,Matrix.mul_assoc,annihilate,Matrix.mul_zero,zero_mulVec]
  rw [← evaluate x (modes N *ᵥ w) j,mulVec_mulVec,inverse,one_mulVec]

theorem projection (y : Lattice N) (s : Fin 4) (a : Fin 3) :
    subst (modes N * read x) (gen (y,s,a)) =
      if a=2 then 0 else gen (x,s,a) := by
  rw [← subst_comp,subst_gen]
  by_cases ha : a=2
  · subst a
    have h (j) : (s,(2:Fin 3)) ≠ labels j := fun e => transverse j (congrArg Prod.snd e.symm)
    simp [modes,h]
  obtain ⟨j,e⟩ := covers s a ha
  rw [if_neg ha]
  simp only [modes,of_apply,← e,distinct.eq_iff,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [subst_gen]
  simp [read]

end
end Paper.FlatMode
