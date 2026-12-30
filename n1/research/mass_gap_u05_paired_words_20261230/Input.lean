import PairedWords.Reading
import PairedWords.Range
import TwistedVacuum.ComplexGauge

/-! Treat coefficients as extra finite-dimensional input variables. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {J K : Type} [Fintype J] [Fintype K]
variable [NeZero n]

def Poly.Regular (P : Poly n a J) : Prop :=
  ∀ j, Measurable (P.coeff j) ∧ ∃ C : ℝ, ∀ U, ‖P.coeff j U‖ ≤ C

abbrev Variables (n : ℕ) (J K : Type) := Config n × (J → ℂ) × (K → ℂ)

def collect (P : Poly n a J) (Q : Poly n a K) (U : Config n) : Variables n J K :=
  (U, (fun j => P.coeff j (mirror a U)), (fun k => Q.coeff k U))

omit [Fintype J] [Fintype K] in
theorem collect_tame {P : Poly n a J} {Q : Poly n a K} (hp : P.Regular) (hq : Q.Regular) :
    Tame (collect P Q) := by
  have l := tame_pi (c := P.coeff) fun j => tame_scalar (hp j).1 (hp j).2
  have r := tame_pi (c := Q.coeff) fun j => tame_scalar (hq j).1 (hq j).2
  exact tame_id.pair ((l.pull (mirror_cont a).measurable).pair r)

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]

def response (P : Poly n a J) (Q : Poly n a K) (F : Fermions (Slot n) A)
    (u m : ℝ) (x : Variables n J K) : ℂ :=
  F.vacuum (((∑ j, conj (x.2.1 j) • (eta (oddList (P.words j)) • antiOp F (P.words j))) *
    (∑ k, x.2.2 k • listOp F (Q.words k))) * heat F (mixed ∅ x.1) u m)

theorem cont_heat (F : Fermions (Slot n) A) (u m : ℝ) :
    Continuous (fun U => heat F (mixed ∅ U) u m) := by
  have hq : Continuous (quantize F) := by
    unfold quantize
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact (continuous_id.matrix_elem i j).smul continuous_const
  have he : Continuous (exponential (A := A)) := NormedSpace.exp_continuous
  exact (continuous_const.mul (he.comp ((hq.comp (mixed_cont ∅)).const_smul u))).mul
    continuous_const

theorem cont_response (P : Poly n a J) (Q : Poly n a K) (F : Fermions (Slot n) A)
    (u m : ℝ) : Continuous (response P Q F u m) := by
  have l : Continuous (fun x : Variables n J K =>
      ∑ j, conj (x.2.1 j) • (eta (oddList (P.words j)) • antiOp F (P.words j))) := by
    refine continuous_finset_sum _ ?_
    intro j _
    exact (Complex.continuous_conj.comp
      ((continuous_apply j).comp continuous_snd.fst)).smul continuous_const
  have r : Continuous (fun x : Variables n J K =>
      ∑ k, x.2.2 k • listOp F (Q.words k)) := by
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp continuous_snd.snd).smul continuous_const
  exact F.vacuum.continuous.comp ((l.mul r).mul ((cont_heat F u m).comp continuous_fst))

theorem tame_value {P : Poly n a J} {Q : Poly n a K} (hp : P.Regular) (hq : Q.Regular)
    (u m : ℝ) : Tame (matrixValue P Q u m) :=
  (collect_tame hp hq).act (cont_response P Q (bitFermions occupation) u m)

#print axioms PairedWords.Poly.Regular
#print axioms PairedWords.Variables
#print axioms PairedWords.collect
#print axioms PairedWords.collect_tame
#print axioms PairedWords.response
#print axioms PairedWords.cont_heat
#print axioms PairedWords.cont_response
#print axioms PairedWords.tame_value

end PairedWords
end
