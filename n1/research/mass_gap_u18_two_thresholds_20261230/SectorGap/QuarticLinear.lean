import SectorGap.QuarticRow

/-!
# Rotation commutes with the quartic correction

Extend the formula separately in all four color columns. Orthogonality
of the adjoint action is used once for each contracted pair.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
namespace SectorGap.LocalOrder.Quartic

def difference (i j k l : Fin 4) (x y z w : Vector) :=
  trace (field i x * (field j y * (field k z * field l w))) -
    (contraction i j x y • (field k z * field l w) -
     contraction i k x z • (field j y * field l w) +
     contraction i l x w • (field j y * field k z) +
     contraction j k y z • (field i x * field l w) -
     contraction j l y w • (field i x * field k z) +
     contraction k l z w • (field i x * field j y))

theorem generator (p q r s : Index) :
    trace (FreeAlgebra.ι ℂ (factor p) * (FreeAlgebra.ι ℂ (factor q) *
      (FreeAlgebra.ι ℂ (factor r) * FreeAlgebra.ι ℂ (factor s)))) = mix p q r s := by
  simpa [four,letters,LatticeGap.word] using on_four p q r s

set_option maxHeartbeats 1200000 in
theorem linear (i j k l : Fin 4) (x y z w : Vector) :
    difference i j k l x y z w = 0 := by
  refine by_coord (fun v => difference i j k l v y z w) ?_ ?_ ?_ x
  · intro v u
    simp only [difference,field_add,left_add,right_add,add_mul,mul_add,add_smul,smul_add,map_add]
    abel
  · intro c v
    simp only [difference,field_smul,left_smul,right_smul,smul_mul_assoc,mul_smul_comm,map_smul]
    module
  intro a
  refine by_coord (fun v => difference i j k l (coord a) v z w) ?_ ?_ ?_ y
  · intro v u
    simp only [difference,field_add,left_add,right_add,add_mul,mul_add,add_smul,smul_add,map_add]
    abel
  · intro c v
    simp only [difference,field_smul,left_smul,right_smul,smul_mul_assoc,mul_smul_comm,map_smul]
    module
  intro b
  refine by_coord (fun v => difference i j k l (coord a) (coord b) v w) ?_ ?_ ?_ z
  · intro v u
    simp only [difference,field_add,left_add,right_add,add_mul,mul_add,add_smul,smul_add,map_add]
    abel
  · intro c v
    simp only [difference,field_smul,left_smul,right_smul,smul_mul_assoc,mul_smul_comm,map_smul]
    module
  intro c
  refine by_coord (fun v => difference i j k l (coord a) (coord b) (coord c) v) ?_ ?_ ?_ w
  · intro v u
    simp only [difference,field_add,left_add,right_add,add_mul,mul_add,add_smul,smul_add,map_add]
    abel
  · intro c v
    simp only [difference,field_smul,left_smul,right_smul,smul_mul_assoc,mul_smul_comm,map_smul]
    module
  intro d
  simp only [difference,field_coord,generator,contraction_coord,mix,two,
    LatticeGap.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,sub_self]

theorem rotated_four (u : SU2) (p q r s : Index) :
    trace (turn u (four p q r s)) = turn u (trace (four p q r s)) := by
  have h := sub_eq_zero.mp (linear p.1 q.1 r.1 s.1
    (rotated u p.2) (rotated u q.2) (rotated u r.2) (rotated u s.2))
  simp only [contraction_turn] at h
  rw [on_four]
  simp only [four,letters,mix,two,LatticeGap.word,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,map_sub,map_add,map_smul,map_mul,field_turn]
  exact h

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.generator
#print axioms SectorGap.LocalOrder.Quartic.linear
#print axioms SectorGap.LocalOrder.Quartic.rotated_four
