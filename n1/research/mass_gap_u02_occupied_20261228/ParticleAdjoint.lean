import XuGap.ParticleColumns

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The particle columns are individual adjoints in the physical form
-/

variable {n : ℕ}

theorem Quaternionic.bar {P : Op n} (h : Quaternionic P) : P.map conj = Pᵀ :=
  congrArg Matrix.transpose h.adjoint

theorem conjugated_right (f : Test (Slot n)) (M : Op n) :
    conjugated (f ᵥ* M) = conjugated f ᵥ* M.map conj :=
  funext fun i => RingHom.map_vecMul conj M f i

theorem bar_neg (f : Test (Slot n)) :
    conjugated (f ᵥ* negChir n) = conjugated f ᵥ* negChir n := by
  rw [conjugated_right,neg_quat.bar,neg_transpose]

theorem bar_posJ (f : Test (Slot n)) :
    conjugated (f ᵥ* posJ n) = conjugated f ᵥ* posJ n := by
  rw [posJ,← Matrix.vecMul_vecMul,conjugated_right,conjugated_right,
    pos_quat.bar,pos_transpose,Jslot_real,Matrix.vecMul_vecMul]

theorem conjugated_unit (i : Slot n) : conjugated (unitRow i) = unitRow i := by
  funext j
  simp [conjugated,unitRow,Pi.single_apply]

variable [NeZero n]

theorem fock_sub (V W Y : Ket (Slot n)) :
    fockForm (V-W) Y = fockForm V Y - fockForm W Y := by
  rw [← fock_conj Y,map_sub,map_sub,fock_conj,fock_conj]

theorem particle_adjoint (f : Test (Slot n)) (V W : Ket (Slot n)) :
    fockForm (destroy n f V) W = fockForm V (create n (conjugated f) W) := by
  rw [destroy,create,backward_apply,backward_apply,LinearMap.sub_apply,LinearMap.sub_apply,
    fock_sub,map_sub,slotX_adjoint,slotY_adjoint,bar_neg,bar_posJ]

theorem creation_adjoint (f : Test (Slot n)) (V W : Ket (Slot n)) :
    fockForm (create n f V) W = fockForm V (destroy n (conjugated f) W) := by
  rw [← fock_conj _ V,particle_adjoint,conjugated_twice,fock_conj]

theorem individual_adjoint (i : Slot n) (V W : Ket (Slot n)) :
    fockForm (destroy n (unitRow i) V) W = fockForm V (create n (unitRow i) W) := by
  rw [particle_adjoint,conjugated_unit]

#print axioms XuGap.OriginalMeasure.Occupied.Quaternionic.bar
#print axioms XuGap.OriginalMeasure.Occupied.conjugated_right
#print axioms XuGap.OriginalMeasure.Occupied.bar_neg
#print axioms XuGap.OriginalMeasure.Occupied.bar_posJ
#print axioms XuGap.OriginalMeasure.Occupied.conjugated_unit
#print axioms XuGap.OriginalMeasure.Occupied.fock_sub
#print axioms XuGap.OriginalMeasure.Occupied.particle_adjoint
#print axioms XuGap.OriginalMeasure.Occupied.creation_adjoint
#print axioms XuGap.OriginalMeasure.Occupied.individual_adjoint

end XuGap.OriginalMeasure.Occupied
