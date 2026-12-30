import SelectedSector.HeatRoster
import SelectedSector.Orbit

/-! The Lorentz action on labels, the central involution and the
momentum action are read before disintegration. No sector-dependent
choice of spin lift, axial current or primitive is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable [MeasurableSpace L] (B : SpinKinematics D.P.action)

structure SpinRegister (D : Heat F L I J) (J₀ : Current Q bar s)
    (B : SpinKinematics D.P.action) where
  spin : B.matrix D.z = -1
  firstBar : ∀ g w, D.a g (bar 0 w) =
    spinEval (conj (B.matrix g (spinUnit 0))) bar (D.a g w)
  current : ∀ g, D.a g (J₀.J 0 0) =
    J₀.axial (B.matrix g (spinUnit 0)) (conj (B.matrix g (spinUnit 0)))
  axis : SpinSlots 1 5 →ₗ[ℂ] W
  orbit : ∀ g, D.a g J₀.B = axis (dottedQuartic (B.matrix g (spinUnit 0)))
  fixed : ∀ g, D.a g s = s
  tensor : ∀ v, ∃ (n : ℕ) (w : Fin n → List SpinEntry) (a : Fin n → W),
    ∀ g, D.a g v = ∑ i, spinMonomial (B.matrix g) (w i) • a i

variable (R : Bundle D X C) (l : Λ)

omit [MeasurableSpace L] in
theorem Bundle.onMomenta (g : L) (k : Momentum) :
    (R.raw l).A.action.onMomenta g k = D.P.action.onMomenta g k :=
  congrArg (fun f : L → FourMomentum →L[ℝ] FourMomentum =>
    jointVector (f g (splitPosition k))) (R.facts l).momentum

def Bundle.spin (B : SpinKinematics D.P.action) : SpinKinematics (R.raw l).A.action where
  matrix := B.matrix
  proper := B.proper
  full := B.full
  rowMeas := B.rowMeas
  momMeas := by simp_rw [R.onMomenta l]; exact B.momMeas
  dual g k u z := by rw [R.onMomenta l]; exact B.dual _ _ _ _

def SpinRegister.lift (A : SpinRegister D J₀ B) (N : Laws J₀ (R.raw l).fields)
    (e : Eligible C (R.spectrum l) (R.raw l).fields) :
    Orbit J₀ (N.motion e) (R.spin l B) where
  spin := by change B.matrix (R.raw l).z = -1; rw [(R.facts l).center]; exact A.spin
  firstBar g w := by
    change (R.raw l).a g (bar 0 w) =
      spinEval (conj (B.matrix g (spinUnit 0))) bar ((R.raw l).a g w)
    rw [(R.facts l).labels]; exact A.firstBar g w
  current g := by
    change (R.raw l).a g (J₀.J 0 0) = _
    rw [(R.facts l).labels]; exact A.current g
  R := A.axis
  orbit g := by
    change (R.raw l).a g J₀.B = _
    rw [(R.facts l).labels]; exact A.orbit g
  fixed g := by
    change (R.raw l).a g s = s
    rw [(R.facts l).labels]; exact A.fixed g
  tensor v := by
    obtain ⟨n,w,a,h⟩ := A.tensor v
    refine ⟨n,w,a,fun g => ?_⟩
    change (R.raw l).a g v = _
    rw [(R.facts l).labels]; exact h g

#print axioms XuGap.SelectedSector.SpinRegister
#print axioms XuGap.SelectedSector.Bundle.onMomenta
#print axioms XuGap.SelectedSector.Bundle.spin
#print axioms XuGap.SelectedSector.SpinRegister.lift
end XuGap.SelectedSector
