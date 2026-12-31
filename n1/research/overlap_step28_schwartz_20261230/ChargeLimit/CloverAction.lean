import ChargeLimit.CloverRotate

/-! Composition acts covariantly on both tori and contravariantly on
oriented links. All three actions are bijective, even for period one. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite

namespace Axes
variable (R : Axes)

def trivial : Axes := ⟨Equiv.refl _,fun _ => false⟩

def chain (S : Axes) : Axes :=
  ⟨R.perm.trans S.perm,fun i => R.rev i ^^ S.rev (R.perm i)⟩

def undo : Axes := ⟨R.perm.symm,fun j => R.rev (R.perm.symm j)⟩

theorem chain_undo : R.chain R.undo = trivial := by
  simp [chain,undo,trivial]

theorem undo_chain : R.undo.chain R = trivial := by
  simp [chain,undo,trivial]

theorem fine_chain (S : Axes) (x : Lattice N) :
    (R.chain S).fine x = S.fine (R.fine x) := by
  funext j
  obtain ⟨i,rfl⟩ := (R.chain S).perm.surjective j
  rw [fine_value,show (R.chain S).perm i = S.perm (R.perm i) from rfl,fine_value,fine_value]
  change (if R.rev i ^^ S.rev (R.perm i) then _ else _) = _
  cases R.rev i <;> cases S.rev (R.perm i) <;> simp

theorem coarse_chain (S : Axes) (x : Lattice N) :
    (R.chain S).coarse x = S.coarse (R.coarse x) := by
  funext j
  obtain ⟨i,rfl⟩ := (R.chain S).perm.surjective j
  rw [coarse_value,show (R.chain S).perm i = S.perm (R.perm i) from rfl,
    coarse_value,coarse_value]
  change (if R.rev i ^^ S.rev (R.perm i) then _ else _) = _
  cases R.rev i <;> cases S.rev (R.perm i) <;> simp

theorem pull_chain (S : Axes) (U : GaugeField N) :
    (R.chain S).pull U = R.pull (S.pull U) := by
  funext e
  simp only [pull,link_pull,fine_chain]
  rfl

def onFine (N : ℕ+) : Equiv.Perm (Lattice N) where
  toFun := R.fine
  invFun := R.undo.fine
  left_inv x := by rw [← fine_chain,chain_undo]; rfl
  right_inv x := by rw [← fine_chain,undo_chain]; rfl

def onCoarse (N : ℕ+) : Equiv.Perm (Lattice N) where
  toFun := R.coarse
  invFun := R.undo.coarse
  left_inv x := by rw [← coarse_chain,chain_undo]; rfl
  right_inv x := by rw [← coarse_chain,undo_chain]; rfl

def onLinks (N : ℕ+) : Equiv.Perm (GaugeField N) where
  toFun := R.pull
  invFun := R.undo.pull
  left_inv U := by rw [← pull_chain,undo_chain]; rfl
  right_inv U := by rw [← pull_chain,chain_undo]; rfl

end Axes
end ChargeLimit.Clover
