import XuGap.ReversedCharge

/-!
# Covariance and localization when the two inner variations are exchanged
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}
open ContinuousLinearMap
variable {A : LorentzAction S L} {g : L} {z : ℂ} {c : ℝ}

theorem SliceTurn.reverse (h : SliceTurn A g e z D Y) :
    SliceTurn A g e (conj z) (adjointSlice D) (adjointSlice Y) := by
  intro b c x y hb hc hx hy wx wy
  have t := congrArg (conj : ℂ → ℂ) (h hb hc hy hx wy wx)
  rw [map_mul,inner_conj_symm,inner_conj_symm] at t
  rw [adjointSlice,adjointSlice,adjoint_inner_right,adjoint_inner_right]
  exact t

theorem SliceTurn.real_boost {E : ℝ} (h : SliceTurn A g e (boostFactor E j) D Y) :
    SliceTurn A g e (boostFactor E j) (adjointSlice D) (adjointSlice Y) := by
  intro b c x y hb hc hx hy wx wy
  have t := SliceTurn.reverse h hb hc hx hy wx wy
  rw [boostFactor,Complex.conj_ofReal] at t
  exact t

theorem ContinuumSector.swap_Q (X : ContinuumSector S L ι) (e : GapScale) (u : WeylPair)
    (D : ℝ → H →L[ℂ] H) :
    variationSlice (X.columnQ e u) (adjointSlice D) =
      (-Complex.I) • adjointSlice (variationSlice (X.columnBar e u) D) := by
  funext c
  simp only [variationSlice,Pi.smul_apply,adjointSlice]
  rw [← reverse_bandAct,X.column_bar_adjoint]

theorem ContinuumSector.swap_bar (X : ContinuumSector S L ι) (e : GapScale) (u : WeylPair)
    (D : ℝ → H →L[ℂ] H) :
    variationSlice (X.columnBar e u) (adjointSlice D) =
      (-Complex.I) • adjointSlice (variationSlice (X.columnQ e u) D) := by
  funext c
  simp only [variationSlice,Pi.smul_apply,adjointSlice]
  rw [← reverse_bandAct,X.column_Q_adjoint]

theorem InnerLimit.reverse (a : InnerLimit X r u D) :
    InnerLimit X r u (adjointSlice D) := by
  rw [InnerLimit,X.swap_Q,X.swap_bar]
  exact ⟨a.2.reverse.scale _,a.1.reverse.scale _⟩

#print axioms XuGap.SliceTurn.reverse
#print axioms XuGap.SliceTurn.real_boost
#print axioms XuGap.ContinuumSector.swap_Q
#print axioms XuGap.ContinuumSector.swap_bar
#print axioms XuGap.InnerLimit.reverse

end XuGap
