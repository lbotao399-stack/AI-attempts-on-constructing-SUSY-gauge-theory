import XuGap.SpinAdjoint
import XuGap.LorentzCoreMap

/-!
# One left spinor Ward identity suffices on the common smooth domain

The scalar boost factor is real and the right charge is fixed
by the adjoint. Neither statement uses an energy estimate.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {u v : WeylPair} {g : L} {E j : ℝ} {e : GapScale} {D Y : ℝ → H →L[ℂ] H} {w : ℂ}

theorem boostFactor_conj (E j : ℝ) : conj (boostFactor E j) = boostFactor E j :=
  Complex.conj_ofReal _

theorem boostFactor_ne (E j : ℝ) : boostFactor E j ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem ContinuumSector.core_pair (X : ContinuumSector S L ι) (u : WeylPair)
    (x y : S.resolution.smooth) : ⟪X.coreQ u x,y⟫_ℂ = ⟪x,X.coreBar u y⟫_ℂ := by
  simp only [coreQ,coreBar,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,X.fields.susy.adj]
  rfl

def SpinTurn (X : ContinuumSector S L ι) (g : L) (E : ℝ) (u v : WeylPair) :=
  ∀ x : S.resolution.smooth, X.coreQ v (X.action.transform g x) =
    boostFactor E (1/2) • X.action.transform g (X.coreQ u x)

theorem SpinTurn.bar (h : SpinTurn X g E u v) (x : S.resolution.smooth) :
    X.coreBar v (X.action.transform g x) =
      boostFactor E (1/2) • X.action.transform g (X.coreBar u x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨a,rfl⟩ : ∃ a, X.action.transform g a = y :=
    ⟨_,X.action.transform_inv g y⟩
  rw [← X.core_pair,h,inner_smul_left,inner_smul_right,boostFactor_conj,
    X.action.transform_inner,X.action.transform_inner,X.core_pair]

#print axioms XuGap.boostFactor_conj
#print axioms XuGap.boostFactor_ne
#print axioms XuGap.ContinuumSector.core_pair
#print axioms XuGap.SpinTurn.bar

end XuGap
