import LinkVolume.FiniteSign
import LatticeDag.PeriodicAlgebra
import SeaDisk.Estimate

/-! Every finite cut is continuous on the whole link space. The original gauge weight is retained at every stage. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}
variable {f : ℕ → ℕ}
open XuGap.OriginalMeasure
variable {z : ℂ} {S : Config n → Op n}
open LatticeDag.Compact LatticeDag.Exchange
variable {P : Config n → Obs n} {B₀ : ℝ}

theorem cut_cont (d : ℕ) : Continuous (finiteOverlap (n:=n) d) := by
  have a := wilsonH_continuous (n:=n)
  have b : Continuous (fun U : Config n => slack (wilsonH U)) :=
    continuous_const.sub (continuous_const.smul (a.pow 2))
  have c : Continuous (fun U : Config n => cutSeries (slack (wilsonH U)) d) :=
    continuous_finset_sum _ (fun k _ => continuous_const.smul (b.pow k))
  exact continuous_const.smul (continuous_const.add (continuous_const.mul
    ((continuous_const.smul a).mul c)))

theorem insertion_cont (h : Continuous S) (g : P ∈ LatticeDag.Compact.Good n) :
    Continuous (SeaDisk.inserted S P) := by
  have a (w : Obs n) : Continuous (fun U => berezinOf (charge*S U) w) :=
    LatticeDag.Periodic.berezinOf_continuous (continuous_const.mul h) w
  unfold SeaDisk.inserted
  induction g using Submodule.span_induction with
  | mem F e =>
    obtain ⟨c,k,w,rfl⟩ := e
    simp only [map_smul,smul_eq_mul]
    exact k.mul (a w)
  | zero => simp; exact continuous_const
  | add F G _ _ x y =>
    simp only [Pi.add_apply,map_add]
    exact x.add y
  | smul c F _ x =>
    simp only [Pi.smul_apply,map_smul]
    exact continuous_const.smul x

theorem cut_summable (β : ℝ) (d : ℕ) (g : P ∈ LatticeDag.Compact.Good n) :
    SummableLinks β (SeaDisk.inserted (finiteOverlap d) P) :=
  summable_links (insertion_cont (cut_cont d) g)

theorem cut_probeable (β : ℝ) (d : ℕ) : Probeable (n:=n) β (finiteOverlap d) :=
  cut_summable β d (good_one _)

#print axioms LinkVolume.cut_cont
#print axioms LinkVolume.insertion_cont
#print axioms LinkVolume.cut_summable
#print axioms LinkVolume.cut_probeable

end LinkVolume
end
