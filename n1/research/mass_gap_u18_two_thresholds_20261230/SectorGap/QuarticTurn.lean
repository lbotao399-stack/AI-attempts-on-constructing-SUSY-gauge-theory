import SectorGap.QuarticLinear

/-! # Rotation on the full algebra of local polynomials -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Quartic

def shapeSpace (d : List Letter) :=
  Submodule.span ℂ {P : Raw | ∃ l : List Factor, l.map Prod.fst = d ∧ P = LatticeGap.word l}

theorem prepend (p : Factor) (d : List Letter) {P : Raw} (h : P ∈ shapeSpace d) :
    FreeAlgebra.ι ℂ p * P ∈ shapeSpace (p.1 :: d) := by
  unfold shapeSpace at h
  refine Submodule.span_induction (p := fun Q _ =>
      FreeAlgebra.ι ℂ p * Q ∈ shapeSpace (p.1 :: d)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨l,rfl,rfl⟩
    exact Submodule.subset_span ⟨p :: l,rfl,(word_cons p l).symm⟩
  · simp only [mul_zero]
    exact zero_mem _
  · intro A B _ _ ha hb
    rw [mul_add]
    exact add_mem ha hb
  · intro c A _ ha
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ha

theorem preserve (u : SU2) (l : List Factor) :
    turn u (LatticeGap.word l) ∈ shapeSpace (l.map Prod.fst) := by
  induction l with
  | nil =>
    rw [show LatticeGap.word [] = 1 from rfl,map_one]
    exact Submodule.subset_span ⟨[],rfl,rfl⟩
  | cons p l ih =>
    have e : turn u (FreeAlgebra.ι ℂ p) =
        ∑ b, (adjColor u p.2 b : ℂ) • FreeAlgebra.ι ℂ (p.1,b) := by
      rw [turn,FreeAlgebra.lift_ι_apply]
    rw [word_cons,map_mul,e,Finset.sum_mul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (prepend (p.1,b) _ ih)

theorem same_shape (l : List Factor) (v : Four)
    (h : l.map Prod.fst = (letters v).map Prod.fst) : ∃ w, l = letters w := by
  rcases v with ⟨⟨i,a⟩,⟨j,b⟩,⟨k,c⟩,⟨t,d⟩⟩
  rcases l with _|⟨p,_|⟨q,_|⟨r,_|⟨s,_|⟨z,l⟩⟩⟩⟩⟩ <;>
    simp [letters,factor] at h
  obtain ⟨e,f,g,u⟩ := h
  refine ⟨((i,p.2),(j,q.2),(k,r.2),(t,s.2)),?_⟩
  simp only [letters,factor,← e,← f,← g,← u,Prod.mk.eta]

theorem vanishes (l : List Factor) (h : ¬ ∃ v, l = letters v)
    {P : Raw} (hp : P ∈ shapeSpace (l.map Prod.fst)) : trace P = 0 := by
  unfold shapeSpace at hp
  refine Submodule.span_induction (p := fun Q _ => trace Q = 0) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k,e,rfl⟩
    rw [on_word]
    rcases classified k with ⟨v,rfl⟩|z
    · exact (h (same_shape l v e.symm)).elim
    exact z
  · exact map_zero _
  · intro A B _ _ ha hb
    rw [map_add,ha,hb,add_zero]
  · intro c A _ e
    rw [map_smul,e,smul_zero]

theorem equivariant (u : SU2) (P : Raw) :
    trace (turn u P) = turn u (trace P) := by
  refine Submodule.span_induction (p := fun Q _ =>
    trace (turn u Q) = turn u (trace Q)) ?_ ?_ ?_ ?_ (mem_word P)
  · rintro _ ⟨l,rfl⟩
    by_cases h : ∃ v, l = letters v
    · obtain ⟨⟨p,q,r,s⟩,rfl⟩ := h
      exact rotated_four u p q r s
    rw [vanishes l h (preserve u l),on_word,(classified l).resolve_left h,map_zero]
  · simp
  · intro A B _ _ ha hb
    rw [map_add,map_add,ha,hb,map_add,map_add]
  · intro c A _ e
    simp only [map_smul,e]

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.prepend
#print axioms SectorGap.LocalOrder.Quartic.preserve
#print axioms SectorGap.LocalOrder.Quartic.same_shape
#print axioms SectorGap.LocalOrder.Quartic.vanishes
#print axioms SectorGap.LocalOrder.Quartic.equivariant
