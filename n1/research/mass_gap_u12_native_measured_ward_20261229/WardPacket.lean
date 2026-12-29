import XuGap.WardIncidence

/-!
# Coefficients with a shared even source

The recurrence keeps both possibilities for the first incidence.
It acts on the remaining coefficient or consumes one later label.
The scalar pair coefficient need not be antisymmetric on its own.
-/

noncomputable section
namespace XuGap.Measured

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

theorem mark_apply (a : I → R) (u : List I → E →ₗ[R] E) (l : List I) (x : E) :
    mark a u l x = mark a (fun k => u k x) l := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    rw [mark, mark, LinearMap.sub_apply, LinearMap.smul_apply, ih]

variable (T : I → E →ₗ[R] E) (b : I → I → R)

/-- Ordered singletons and signed pair contractions. The guarded recursive
call is only used on shorter lists, by mark_local. -/
def packet : List I → (E →ₗ[R] E)
  | [] => LinearMap.id
  | i :: l => (T i).comp (packet l) +
      mark (b i) (fun k => if _h : k.length < l.length then packet k else 0) l
termination_by l => l.length
decreasing_by all_goals simp_all <;> omega

theorem packet_empty (x : E) : packet T b [] x = x := by
  rw [packet, LinearMap.id_apply]

theorem packet_cons (i : I) (l : List I) (x : E) :
    packet T b (i :: l) x =
      T i (packet T b l x) + mark (b i) (fun k => packet T b k x) l := by
  rw [packet, LinearMap.add_apply, LinearMap.comp_apply, mark_apply]
  congr 1
  exact mark_local _ l fun k hk => by simp [hk]

theorem packet_one (i : I) (x : E) : packet T b [i] x = T i x := by
  rw [packet_cons, packet_empty, mark, add_zero]

theorem packet_two (i j : I) (x : E) :
    packet T b [i,j] x = T i (T j x) + b i j • x := by
  rw [packet_cons, packet_one, mark, packet_empty, mark, sub_zero]

theorem packet_three (i j k : I) (x : E) :
    packet T b [i,j,k] x = T i (T j (T k x)) + b j k • T i x +
      (b i j • T k x - b i k • T j x) := by
  rw [packet_cons, packet_two, map_add, map_smul, mark, mark, mark, sub_zero, packet_one,
    packet_one]

#print axioms XuGap.Measured.mark_apply
#print axioms XuGap.Measured.packet
#print axioms XuGap.Measured.packet_empty
#print axioms XuGap.Measured.packet_cons
#print axioms XuGap.Measured.packet_one
#print axioms XuGap.Measured.packet_two
#print axioms XuGap.Measured.packet_three

end XuGap.Measured
