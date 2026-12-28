import XuGap.AdjointFields

/-!
# The phase on the adjoint of a physical variation

Reversing the product contributes a minus sign for even input.
The complex conjugate of the phase of the charge is essential.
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

theorem descentPhase_conj : -conj descentPhase = Complex.I * descentPhase := by
  have h : conj descentPhase * descentPhase = 1 := by
    rw [Complex.conj_mul',descentPhase_norm]
    norm_num
  apply mul_right_cancel₀ (show descentPhase ≠ 0 from Complex.exp_ne_zero _)
  rw [neg_mul,h,mul_assoc,descentPhase_sq,Complex.I_mul_I]

theorem bandAct_adjoint (Q A : H →L[ℂ] H) :
    adjoint (bandAct Q false A) = Complex.I • bandAct (adjoint Q) false (adjoint A) := by
  change adjoint (descentPhase • (Q*A - A*Q)) =
    Complex.I • (descentPhase • (adjoint Q * adjoint A - adjoint A * adjoint Q))
  rw [map_smulₛₗ,map_sub,product_adjoint,product_adjoint,smul_smul,
    ← descentPhase_conj,neg_smul,← smul_neg,neg_sub]

theorem reverse_bandAct (Q A : H →L[ℂ] H) :
    bandAct (adjoint Q) false (adjoint A) = (-Complex.I) • adjoint (bandAct Q false A) := by
  rw [bandAct_adjoint,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem ContinuumSector.column_Q_adjoint (X : ContinuumSector S L ι)
    (e : GapScale) (u : WeylPair) (d : ℝ) :
    adjoint (X.columnQ e u d) = X.columnBar e u d := by
  rw [columnQ,columnBar,map_smulₛₗ,rootScale,Complex.conj_ofReal,X.spin_adjoint]

theorem ContinuumSector.column_bar_adjoint (X : ContinuumSector S L ι)
    (e : GapScale) (u : WeylPair) (d : ℝ) :
    adjoint (X.columnBar e u d) = X.columnQ e u d := by
  rw [← X.column_Q_adjoint,adjoint_adjoint]

#print axioms XuGap.descentPhase_conj
#print axioms XuGap.bandAct_adjoint
#print axioms XuGap.reverse_bandAct
#print axioms XuGap.ContinuumSector.column_Q_adjoint
#print axioms XuGap.ContinuumSector.column_bar_adjoint

end XuGap
