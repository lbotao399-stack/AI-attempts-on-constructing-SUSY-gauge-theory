import WilsonPatch.WedgePhase
import PairedLimit
import PairControl

/-!
# Unit normalization of the four new columns in the original Fock space
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}

theorem symplectic (u v : Fields n) :
    ⟪u,gridJ physicalJ v⟫_ℂ = -⟪v,gridJ physicalJ u⟫_ℂ := by
  have h := field_anti (gridJ physicalJ u) v
  rw [field_square,inner_neg_left,inner_conj_symm] at h
  rw [←h,neg_neg]

theorem own_partner (u : Fields n) : ⟪u,gridJ physicalJ u⟫_ℂ = 0 := by
  have h := symplectic u u
  linear_combination h / 2

variable {u v : Fields n}

theorem four_orth (p : ⟪v,u⟫_ℂ = 0) (q : ⟪v,gridJ physicalJ u⟫_ℂ = 0) :
    (fourColumns u v).Pairwise fun x y => ⟪x,y⟫_ℂ = 0 := by
  have a := inner_eq_zero_symm.mp p
  have b := inner_eq_zero_symm.mp q
  have c := symplectic u v
  rw [q,neg_zero] at c
  have e := field_anti u v
  rw [a,map_zero] at e
  simp only [fourColumns,List.pairwise_cons,List.forall_mem_cons,own_partner,a,b,c,e]
  simp

theorem four_unit (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) :
    ∀ z ∈ fourColumns u v, ‖z‖ = 1 := by
  simp [fourColumns,fieldJ_norm,nu,nv]

variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}

theorem four_in (hu : u ∈ missing d.F) (hv : v ∈ missing d.F) :
    ∀ w ∈ fourColumns u v, w ∈ missing d.F := by
  simp [fourColumns,hu,hv,graph_partner d hu,graph_partner d hv]

theorem target_unit (o : Ordered Z) (hz : Z.D.det ≠ 0)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (p : ⟪v,u⟫_ℂ = 0) (q : ⟪v,gridJ physicalJ u⟫_ℂ = 0) :
    ‖filled (fourColumns u v ++ columns Z.R)‖ = 1 := by
  apply filled_norm
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact four_unit nu nv _ h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact right_norm o i
  rw [List.pairwise_append]
  refine ⟨four_orth p q,?_,?_⟩
  · apply List.pairwise_ofFn.mpr
    intro i j ij
    rw [o.coordinate,Pi.single_eq_of_ne ij.ne]
  · intro x hx y hy
    exact (mem_orthogonal _ _).mp (right_clear hz y hy) x (four_in hu hv x hx)

theorem target_phase (o : Ordered Z) (a : Roster (physicalPlus n) k)
    (l : List (Fields n)) (sz : m + l.length = 6*n^4) (p : ∀ u ∈ l, u ∈ physicalPlus n)
    (unit : ‖filled (l ++ columns Z.R)‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ filled (l ++ columns Z.R) = z • a.ket := by
  refine full_phase a _ ?_ ?_ unit
  · rw [List.length_append,columns,List.length_ofFn,←roster_size a,physicalPlus_rank]
    omega
  · intro x hx
    exact (List.mem_append.mp hx).elim (p _) (right_plus o _)

#print axioms XuGap.MagneticGrid.WilsonPatch.symplectic
#print axioms XuGap.MagneticGrid.WilsonPatch.own_partner
#print axioms XuGap.MagneticGrid.WilsonPatch.four_orth
#print axioms XuGap.MagneticGrid.WilsonPatch.four_unit
#print axioms XuGap.MagneticGrid.WilsonPatch.four_in
#print axioms XuGap.MagneticGrid.WilsonPatch.target_unit
#print axioms XuGap.MagneticGrid.WilsonPatch.target_phase

end XuGap.MagneticGrid.WilsonPatch
