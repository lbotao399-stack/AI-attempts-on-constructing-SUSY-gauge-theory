import SectorGap.JetReorder

/-!
# Replacement in the free algebra

All colors of a letter are chosen simultaneously. This gives an
equivariant algebra map, the identity on ordered expressions.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
namespace SectorGap.LocalOrder.Jets

structure LetterMap (p : Letter) where
  row : Triple
  action : Rotates row
  bound : ∀ a, row a ∈ grade p.weight
  value : ∀ Φ : Smooth, ∀ a, Φ.value (row a) = Φ.factor (p,a)

def keep (p : Letter) (h : Standard p) : LetterMap p :=
  ⟨base p,base_rotates p,fun a => grade_letter (p,a) h,
    fun Φ a => FreeAlgebra.lift_ι_apply Φ.factor (p,a)⟩

theorem supply (p : Letter) : Nonempty (LetterMap p) := by
  rcases p with ⟨ds,μ,ν⟩|⟨ds,α⟩
  · exact ⟨keep _ trivial⟩
  obtain ⟨Q,a,b,c⟩ := spin_all α ds
  exact ⟨⟨Q,a,b,c⟩⟩

open scoped Classical in
def select (p : Letter) : LetterMap p :=
  if h : Standard p then keep p h else Classical.choice (supply p)

def normalize : Raw →ₐ[ℂ] Raw := FreeAlgebra.lift ℂ fun p => (select p.1).row p.2

theorem normalize_letter (p : Factor) :
    normalize (FreeAlgebra.ι ℂ p) = (select p.1).row p.2 := FreeAlgebra.lift_ι_apply _ _

theorem normalize_word (l : List Factor) : normalize (word l) ∈ grade (wordWeight l) := by
  induction l with
  | nil => rw [show word [] = 1 from rfl,map_one]; exact grade_one
  | cons p l ih =>
    rw [word_cons,map_mul,normalize_letter]
    exact grade_mul ((select p.1).bound p.2) ih

theorem normalize_turn (u : SU2) (P : Raw) :
    normalize (turn u P) = turn u (normalize P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | grade1 p =>
    rw [Wick.turned,normalize_letter,(select p.1).action,map_sum]
    simp only [map_smul,normalize_letter]
  | mul P Q h k => rw [map_mul,map_mul,h,k,map_mul,map_mul]
  | add P Q h k => rw [map_add,map_add,h,k,map_add,map_add]

theorem normalize_value (Φ : Smooth) (P : Raw) : Φ.value (normalize P) = Φ.value P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes,AlgHom.commutes]
  | grade1 p => rw [normalize_letter,(select p.1).value]; exact (FreeAlgebra.lift_ι_apply _ _).symm
  | mul P Q h k => rw [map_mul,map_mul,h,k,map_mul]
  | add P Q h k => rw [map_add,map_add,h,k,map_add]

theorem normalize_class (P : Raw) :
    classicalZero.mkQ (normalize P) = classicalZero.mkQ P := by
  apply (Submodule.Quotient.eq classicalZero).mpr
  exact mem_zero.mpr fun Φ => by rw [map_sub,normalize_value,sub_self]

theorem normalize_fixed {m : ℕ} {P : Raw} (h : P ∈ grade m) : normalize P = P := by
  unfold grade at h
  induction h using Submodule.span_induction with
  | mem Q k =>
    obtain ⟨l,e,s,rfl⟩ := k
    clear e m
    induction l with
    | nil => exact map_one normalize
    | cons p l ih =>
      rw [word_cons,map_mul,ih (fun q hq => s q (List.mem_cons_of_mem _ hq)),normalize_letter,
        select,dif_pos (s p List.mem_cons_self)]
      rfl
  | zero => rw [map_zero]
  | add A B _ _ ha hb => rw [map_add,ha,hb]
  | smul c A _ ha => rw [map_smul,ha]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.normalize_word
#print axioms SectorGap.LocalOrder.Jets.normalize_turn
#print axioms SectorGap.LocalOrder.Jets.normalize_value
#print axioms SectorGap.LocalOrder.Jets.normalize_class
#print axioms SectorGap.LocalOrder.Jets.normalize_fixed
