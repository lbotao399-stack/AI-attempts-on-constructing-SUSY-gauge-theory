import BorelAction
import PairPart
import XuGap.SpinColumnPair

/-!
# The two actions on nested energy cutoffs, including the zero band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {d e : ℝ}

structure BandGenerator (J : JointSpectrum H) (Q : ℝ → H →L[ℂ] H) : Prop where
  right : ∀ {d e : ℝ}, 0 ≤ d → d ≤ e → Q e * J.cut d = Q d
  borel : ∀ {e : ℝ}, 0 ≤ e → ∀ {f : FourMomentum → ℂ}, BoundedSymbol f → Commute (Q e) (J.read f)

variable {Q : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem BandGenerator.left (a : BandGenerator J Q) (hd : 0 ≤ d) (h : d ≤ e) :
    J.cut d * Q e = Q d :=
  (a.borel (hd.trans h) (energySymbol_bounded d)).symm.eq.trans (a.right hd h)

theorem core_low (Z₀ : ContinuumSector J L ι) (hd : 0 ≤ d) (h : d ≤ e) (v : H) :
    Z₀.energy.core (hd.trans h) (J.cut d v) = Z₀.energy.core hd v := by
  apply Subtype.ext
  change J.cut e (J.cut d v) = J.cut d v
  rw [← ContinuousLinearMap.mul_apply,cut_right J h]

theorem dotted_generator (same : q.physical = Z₀.fields.susy) (z : WeylPair) :
    BandGenerator J (fun e => Z₀.spinBandBar e (conj z)) where
  right := by
    intro d e hd h
    have r (i : Fin 2) : Z₀.fields.susy.bandBar Z₀.energy i e * J.cut d =
        Z₀.fields.susy.bandBar Z₀.energy i d := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.mul_apply,Superalgebra.bandBar,Superalgebra.bandBar,
        dif_pos hd,dif_pos (hd.trans h)]
      change (Z₀.fields.susy.bar i (Z₀.energy.core (hd.trans h) (J.cut d v)):H) =
        (Z₀.fields.susy.bar i (Z₀.energy.core hd v):H)
      rw [core_low Z₀ hd h]
    simp only [ContinuumSector.spinBandBar,spinEval,add_mul,smul_mul_assoc,r]
  borel := by
    intro e he f hf
    exact read_commutes (P := P) q same (fun x => (Z₀.spin_motion (conj z) he x).2) hf

def polar_moment (J : JointSpectrum H) (i : Fin 2) (y : WeylPair) (e : ℝ) :=
  spinEval y (J.pauli e i)

omit [CompleteSpace H] in
theorem moment_generator (J : JointSpectrum H) (i : Fin 2) (y : WeylPair) :
    BandGenerator J (polar_moment J i y) where
  right := by
    intro d e _ h
    have r (j : Fin 4) := J.axis_nested j h
    simp only [polar_moment,spinEval,JointSpectrum.pauli,pauliEntry]
    split_ifs <;> simp only [add_mul,sub_mul,smul_mul_assoc,r]
  borel := by
    intro e _ f hf
    have r (j : Fin 4) : J.axisMoment j e * J.read f = J.read f * J.axisMoment j e :=
      (J.borel_commute (momentum_bounded _ _) hf).eq
    change polar_moment J i y e * _ = _ * polar_moment J i y e
    simp only [polar_moment,spinEval,JointSpectrum.pauli,pauliEntry]
    split_ifs <;> simp only [mul_add,mul_sub,add_mul,sub_mul,smul_mul_assoc,mul_smul_comm,r]

#print axioms XuGap.EnergyUnits.BandGenerator.left
#print axioms XuGap.EnergyUnits.core_low
#print axioms XuGap.EnergyUnits.dotted_generator
#print axioms XuGap.EnergyUnits.moment_generator
end EnergyUnits
end XuGap
