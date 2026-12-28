import XuGap.WilsonTurn
import XuGap.ReadScale

/-!
# Charge, energy and translation conventions in the reference units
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

theorem ContinuumSector.reference_Q (X : ContinuumSector S L ι) (u : WeylPair) :
    X.columnQ physicalUnit u = fun d => X.spinBandQ d u := by
  funext
  simp [columnQ,physicalUnit,rootScale]

theorem ContinuumSector.reference_bar (X : ContinuumSector S L ι) (u : WeylPair) :
    X.columnBar physicalUnit u = fun d => X.spinBandBar d u := by
  funext
  simp [columnBar,physicalUnit,rootScale]

theorem ContinuumSector.reference_pair (X : ContinuumSector S L ι) (u : WeylPair) :
    BandFamily S (X.columnQ physicalUnit u) ∧ BandFamily S (X.columnBar physicalUnit u) := by
  rw [X.reference_Q,X.reference_bar]
  exact X.spin_family u

theorem ContinuumSector.reference_read (X : ContinuumSector S L ι)
    (χ : CompactTransfer) (D : ℝ → H →L[ℂ] H) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    shellRead χ.test (s*c) (sliceTranslate S physicalUnit D c) =
      X.shell.read χ.test D c s := by
  rw [X.slice_band_read _ _ _ hc.le,ShellTranslations.read_band]
  simp only [physicalUnit,mul_one]

theorem ContinuumSector.reference_orbit (X : ContinuumSector S L ι)
    (D : ℝ → H →L[ℂ] H) {c : ℝ} (hc : 0 < c) :
    sliceTranslate S physicalUnit D c = fun x => X.shell.shift c x (D c) := by
  funext x
  change S.moving _ _ _ _ = S.finiteShift _ _ _
  simp only [physicalUnit,inv_one,one_smul,mul_one,JointSpectrum.moving,
    S.finiteShift_apply,max_eq_left hc.le]

#print axioms XuGap.ContinuumSector.reference_Q
#print axioms XuGap.ContinuumSector.reference_bar
#print axioms XuGap.ContinuumSector.reference_pair
#print axioms XuGap.ContinuumSector.reference_read
#print axioms XuGap.ContinuumSector.reference_orbit

end XuGap
