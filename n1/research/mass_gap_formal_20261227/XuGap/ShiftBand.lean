import XuGap.BandRead

/-!
# Testing the ordered pair with the physical translation action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap FourierTransform
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ → H →L[ℂ] H} {Ω : H} {S : JointSpectrum H} {E s : ℝ}

variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] (X : ContinuumSector S Λ ι)
  {Q : ℝ → H →L[ℂ] H}

theorem ContinuumSector.shift_act (E : ℝ) (x : Momentum) (A : H →L[ℂ] H) :
    X.shell.shift E x A = S.transport x (compressed (S.cut (max E 0)) A) :=
  S.finiteShift_apply E x A

theorem ContinuumSector.shift_pair (E : ℝ) (x y : Momentum) (A : H →L[ℂ] H) :
    X.shell.shift E x (X.shell.shift E y A) = X.shell.shift E (x+y) A := by
  simp only [X.shift_act,S.transport_add,← S.transport_cut]
  congr 2
  rw [compressed,compressed,← mul_assoc,← mul_assoc,S.nested le_rfl,
    mul_assoc _ (S.cut _) (S.cut _),S.nested le_rfl]

theorem ContinuumSector.shift_charge (h : BandFamily S Q) (he : 0 < E)
    (p : Bool) (A : H →L[ℂ] H) (x : Momentum) :
    X.shell.shift E x (bandAct (Q E) p A) = bandAct (Q E) p (X.shell.shift E x A) := by
  rw [X.shift_act,X.shift_act,max_eq_left he.le,← h.sandwich he le_rfl,
    S.transport_apply,S.transport_apply]
  exact (bandAct_sides (h.motion he _).eq (h.motion he _).symm.eq p _).symm

theorem ContinuumSector.shift_null (he : 0 < E) (u : WeylPair)
    (A : H →L[ℂ] H) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => X.shell.shift E y A)
      (S.rayAct u E (X.shell.shift E x A)) x (spinRay u) := by
  have h : DirectionSymbol E ((1:ℝ) • spinRay u) (raySymbol E u) := by
    rw [one_smul]
    exact S.ray_direction E u
  have k := h.derivative A S x
  unfold JointSpectrum.moving at k
  simp only [one_smul,(S.read_ray E u).2] at k
  simp only [X.shift_act,max_eq_left he.le,JointSpectrum.rayAct,bandAct_translation]
  exact k

#print axioms XuGap.ContinuumSector.shift_act
#print axioms XuGap.ContinuumSector.shift_pair
#print axioms XuGap.ContinuumSector.shift_charge
#print axioms XuGap.ContinuumSector.shift_null

end XuGap
