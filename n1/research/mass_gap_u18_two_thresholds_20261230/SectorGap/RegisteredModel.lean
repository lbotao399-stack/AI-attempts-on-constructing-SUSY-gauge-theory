import SectorGap.Bare
import SectorGap.UnitCurrent

/-!
# Attach the physical multiplet to the literal U18 output

First register the preliminary field model. Then use the sector
constructed by the U18 receiver itself as the argument of the current
and multiplet construction. All later label, equation, tensor and
source proofs are applied to this second model.
-/

noncomputable section
open GoT GoT.Ward XuGap
namespace SectorGap.Register

variable {T : Theory} (M : Model T) (Fr : Frame M) (h : SYM T)

theorem action_pins : ActionPins M.toBase (registry M Fr h).sector.action :=
  ⟨M.lor,M.position⟩

theorem field_pins (p : FieldPins M.toBase M.Z.fields) :
    FieldPins M.toBase (registry M Fr h).sector.fields where
  vacuum := M.vacuum
  grade := M.grade
  parity := M.parity
  Q i v u e := by
    change ((Q M.Z i).act v : T.H) = _
    rw [q_act]
    exact p.Q i v u e
  bar i v u e := by
    change ((B M.Z i).act v : T.H) = _
    rw [b_act]
    exact p.bar i v u e
  P j v u e := by
    change ((actualRNMomentumRegister M.J j).act v : T.H) = _
    rw [p_act M.Z]
    exact p.P j v u e
  smear f hf b V z v u e := by
    change (((selected M.Z).smear (b,lab T V z) f).act v : T.H) = _
    rw [smear]
    exact p.smear f hf b V z v u e
  continuous i u v := ((registry M Fr h).sector.fields.form i).continuous u v
  translate := (registry M Fr h).sector.translate

theorem all_readings (i : Bool × Lab T) (x : Momentum) (v w : M.J.resolution.smooth) :
    ((registry M Fr h).sector.fields.form i).read x v w = (M.Z.fields.form i).read x v w :=
  read M.Z i x v w

theorem all_smears (i : Bool × Lab T) (f : SpaceTest) :
    (registry M Fr h).sector.fields.smear i f = M.Z.fields.smear i f :=
  smear M.Z i f

def HasRegistry (M : Model T) : Prop :=
  ∃ G : ActualRNU18Registry M.J (Lab T) SL2, M.Z = G.sector

include Fr in
theorem attach (mul : UnitCurrent.UnitMultiplet)
    (p : FieldPins M.toBase M.Z.fields)
    (c : ∀ b v, M.Z.fields.conjugate (b,v) = (b,WardProof.FieldsModel.st h v)) :
    ∃ N : Model T, N.c = 1 ∧ HasRegistry N ∧
      ∀ b v, N.Z.fields.conjugate (b,v) = (b,WardProof.FieldsModel.st h v) := by
  exact UnitCurrent.attach mul h M.toBase (registry M Fr h).sector (action_pins M Fr h)
    (field_pins M Fr h p)
    (fun d Y =>
      (∃ G : ActualRNU18Registry d.J (Lab T) SL2, Y = G.sector) ∧
      ∀ b v, Y.fields.conjugate (b,v) = (b,WardProof.FieldsModel.st h v))
    ⟨⟨registry M Fr h,rfl⟩,c⟩

#print axioms SectorGap.Register.action_pins
#print axioms SectorGap.Register.field_pins
#print axioms SectorGap.Register.all_readings
#print axioms SectorGap.Register.all_smears
#print axioms SectorGap.Register.attach

end SectorGap.Register
