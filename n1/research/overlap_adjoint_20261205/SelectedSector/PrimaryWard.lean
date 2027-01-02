import SelectedSector.PrimaryRest

/-! Transport the single primary Ward column and its reflected
label through the physical lower Pauli conversion, with the signs
of both spatial translations and the epsilon exchange retained. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

theorem Primary.q_move (i : Fin 2) : Moves S (R.G.Q i) := by
  have h (j : Fin 2) : Moves S (originalLowerBar851 R.G j) :=
    actualPresectorBar_move S _ (R.generator 0).cutoff R.generator j
  fin_cases i
  · exact Moves.unneg (h 1)
  · exact h 0

theorem Primary.bar_move (i : Fin 2) : Moves S (R.G.bar i) := by
  have h (j : Fin 2) : Moves S (originalLowerQ851 R.G j) :=
    actualPresectorQ_move S _ (R.generator 0).cutoff R.generator j
  fin_cases i
  · exact Moves.unneg (h 1)
  · exact h 0

theorem Primary.origin (i : Fin 2) (p : Bool) (w : W) :
    AtOrigin (R.M (p,w)) (R.M (!p,R.c • R.q i w)) p (R.G.Q i) (R.G.bar i) :=
  (R.ward i p w).origin ((R.K.wordFlux S).qReg i) ((R.K.wordFlux S).bReg i)
    ((R.K.wordFlux S).qRead i) ((R.K.wordFlux S).bRead i)

theorem Primary.back (i : Fin 2) (p : Bool) (w : W) :
    AtOrigin (R.M (p,w)) (R.M (!p,originalPrimaryAdjointLabel851 R.bar R.lam R.c i w)) p
      (R.G.bar i) (R.G.Q i) := by
  have hm := R.reflect p (R.flip p w)
  rw [R.involutive p w] at hm
  exact (R.origin i p (R.flip p w)).adjoint hm (R.reflectedLabel i p w)

theorem Primary.q_action (i : Fin 2) (f : SpaceTest) (p : Bool) (w : W) :
    gradedDiff (R.G.Q i) (R.smear f p w) p = R.smear f (!p) (R.c • R.q i w) :=
  (R.origin i p w).smear (R.q_move i) (R.bar_move i) (R.G.adj_bar i) f

theorem Primary.bar_action (i : Fin 2) (f : SpaceTest) (p : Bool) (w : W) :
    gradedDiff (R.G.bar i) (R.smear f p w) p =
      R.smear f (!p) (originalPrimaryAdjointLabel851 R.bar R.lam R.c i w) :=
  (R.back i p w).smear (R.bar_move i) (R.q_move i) (R.G.adj i) f

theorem Primary.signed (p : Bool) (w : W) (f : SpaceTest) :
    Signed R.grade.core (R.smear f p w) p :=
  (R.spin R.z (p,w)).sign R.square R.trivial (R.parity (p,w)) f

#print axioms XuGap.SelectedSector.Primary.q_move
#print axioms XuGap.SelectedSector.Primary.bar_move
#print axioms XuGap.SelectedSector.Primary.origin
#print axioms XuGap.SelectedSector.Primary.back
#print axioms XuGap.SelectedSector.Primary.q_action
#print axioms XuGap.SelectedSector.Primary.bar_action
#print axioms XuGap.SelectedSector.Primary.signed
end XuGap.SelectedSector
