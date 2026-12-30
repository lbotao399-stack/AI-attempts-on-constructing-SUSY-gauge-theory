import QlRow
import VcEnd

/-!
# A row commutes with translations on compact local vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A : Module.End ℂ T.U.smooth}

theorem shift (s : Seed T) (r : Row T A) (x : E4) (v : T.U.smooth)
    (h : v ∈ T.localVectors) : A (T.U.move x v) = T.U.move x (A v) := by
  have o : T.U.move x T.Ω = T.Ω := Subtype.ext (s.vacuum_trans x)
  have z : T.U.move x (0 : T.U.smooth) = 0 := Subtype.ext (map_zero (T.U.trans x))
  have m (V : T.L) (f : Test) (w : T.U.smooth) :
      T.U.move x (T.field V f w) = T.field V (Deriv.tr x f) (T.U.move x w) :=
    Subtype.ext (s.field_trans _ _ _ _ (fun y => by simp [Deriv.tr]) _)
  unfold Theory.localVectors at h
  induction h using Submodule.span_induction with
  | mem v e =>
    obtain ⟨l,c,rfl⟩ := e
    induction l with
    | nil =>
      change A (T.U.move x T.Ω) = T.U.move x (A T.Ω)
      rw [o,r.kills _ s.vacuum_trans,z]
    | cons a l ih =>
      have f := c a (List.mem_cons_self ..)
      have t := OddLocal.compact_tr a.2 f x
      obtain ⟨D,j⟩ := r.insert a.1
      have k := ih fun p hp => c p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
      rw [m,j _ t,j _ f,k,Move.move_add,m,m]
  | zero => rw [z,map_zero,z]
  | add v w _ _ i j => rw [Move.move_add,map_add,i,j,map_add,Move.move_add]
  | smul c v _ i => rw [Move.move_smul,map_smul,i,map_smul,Move.move_smul]

#print axioms ChargeLift.shift
end ChargeLift
