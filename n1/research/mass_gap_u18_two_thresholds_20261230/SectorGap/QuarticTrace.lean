import SectorGap.ContactBridge
import LatticeDag.Symmetry

/-!
# Six signed contractions at weight twelve

The four gluino factors can have arbitrary spin and color. The map
keeps the two surviving factors in their original order. Its output
has weight six. Powers of the lattice spacing enter separately.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Quartic

abbrev Index := Fin 4 × Fin 3
abbrev Four := Index × Index × Index × Index

def factor (p : Index) : Factor := (.gluino [] p.1,p.2)
def letters (v : Four) := [factor v.1,factor v.2.1,factor v.2.2.1,factor v.2.2.2]
def link (p q : Index) : ℂ := if p.2 = q.2 then chargeSpin p.1 q.1 else 0
def two (p q : Index) := LatticeGap.word [factor p,factor q]
def four (p q r s : Index) := LatticeGap.word (letters (p,q,r,s))

def mix (p q r s : Index) :=
  link p q • two r s - link p r • two q s + link p s • two q r +
  link q r • two p s - link q s • two p r + link r s • two p q

def term : List Factor → Raw
  | [(.gluino [] i,a),(.gluino [] j,b),(.gluino [] k,c),(.gluino [] l,d)] =>
      mix (i,a) (j,b) (k,c) (l,d)
  | _ => 0

def trace : Raw →ₗ[ℂ] Raw :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid Factor => term l.toList) ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Factor)).toLinearMap

theorem on_word (l : List Factor) : trace (LatticeGap.word l) = term l := by
  rw [trace,LinearMap.comp_apply]
  erw [equiv_word,Finsupp.linearCombination_single]
  rw [one_smul]
  rfl

theorem on_four (p q r s : Index) : trace (four p q r s) = mix p q r s := by
  rw [four,on_word]
  rfl

theorem embedding : Function.Injective letters := by
  rintro ⟨⟨i,a⟩,⟨j,b⟩,⟨k,c⟩,⟨l,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩,⟨m,u⟩,⟨v,w⟩⟩
  simp [letters, factor]

theorem weight (v : Four) : wordWeight (letters v) = 12 := by
  simp [wordWeight,letters,factor,Letter.weight]

theorem classified (l : List Factor) : (∃ v, l = letters v) ∨ term l = 0 := by
  unfold term
  split
  · left
    exact ⟨((_,_),(_,_),(_,_),(_,_)),rfl⟩
  exact Or.inr rfl

theorem word_sum (l : List Factor) :
    trace (LatticeGap.word l) =
      ∑ v : Four, coeffL (letters v) (LatticeGap.word l) • term (letters v) := by
  classical
  have e (v : Four) : coeffL (letters v) (LatticeGap.word l) =
      if l = letters v then 1 else 0 := coeff_word _ _
  rw [on_word]
  by_cases h : ∃ v, l = letters v
  · obtain ⟨v,rfl⟩ := h
    simp only [e,embedding.eq_iff,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
  · push_neg at h
    rw [(classified l).resolve_left (by simpa using h)]
    simp [e,h]

theorem finite (P : Raw) :
    trace P = ∑ v : Four, coeffL (letters v) P • term (letters v) := by
  refine Submodule.span_induction (p := fun Q _ =>
    trace Q = ∑ v : Four, coeffL (letters v) Q • term (letters v)) ?_ ?_ ?_ ?_ (mem_word P)
  · rintro _ ⟨l,rfl⟩
    exact word_sum l
  · simp
  · intro A B _ _ ha hb
    simp only [map_add,ha,hb,add_smul,Finset.sum_add_distrib]
  · intro c A _ h
    simp only [map_smul,h,Finset.smul_sum,smul_eq_mul,mul_smul]

theorem small {m : ℕ} (hm : m < 12) {P : Raw} (h : P ∈ rawDim m) : trace P = 0 := by
  unfold rawDim at h
  refine Submodule.span_induction (p := fun Q _ => trace Q = 0) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨l,_,hl,rfl⟩
    rw [on_word]
    rcases classified l with ⟨v,rfl⟩|e
    · rw [weight] at hl
      omega
    exact e
  · exact map_zero _
  · intro A B _ _ ha hb
    rw [map_add,ha,hb,add_zero]
  · intro c A _ e
    rw [map_smul,e,smul_zero]

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.on_word
#print axioms SectorGap.LocalOrder.Quartic.on_four
#print axioms SectorGap.LocalOrder.Quartic.embedding
#print axioms SectorGap.LocalOrder.Quartic.weight
#print axioms SectorGap.LocalOrder.Quartic.classified
#print axioms SectorGap.LocalOrder.Quartic.word_sum
#print axioms SectorGap.LocalOrder.Quartic.finite
#print axioms SectorGap.LocalOrder.Quartic.small
