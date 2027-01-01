import ExactContacts.ChordPrice
import XuGap.ActualU1GaugeContinuityU01

/-!
# Borel radial transport on all links
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1GaugeContinuityU01

theorem scale_continuous (t : ℝ) : Continuous (fun u => scale u t) :=
  continuous_const.sub (continuous_const.mul
    (((continuous_const.sub fundamental_continuous).norm).pow _))

theorem move_measurable (t : ℝ) : Measurable (fun u => move u t) := by
  letI : MeasurableSpace Mat2 := borel Mat2
  letI : BorelSpace Mat2 := ⟨rfl⟩
  have i := fundamental_continuous.isClosedEmbedding XuGap.ActualSU2HaarU01.mat_injective
  apply (i.isEmbedding.measurableEmbedding i.isClosed_range.measurableSet).measurable_comp_iff.mp
  have e : fundamental ∘ (fun u => move u t) =
      fun u => if 0 < scale u t then scaled u t else (1:Mat2) := by
    funext u
    simp only [Function.comp_apply]
    by_cases a : 0 < scale u t
    · rw [move_matrix a,if_pos a]
    rw [move,dif_neg a,if_neg a,fund_one]
  rw [e]
  have r := (scale_continuous t).sqrt
  have q : Continuous (fun u => chord u t) :=
    continuous_const.add (continuous_const.smul fundamental_continuous)
  exact Measurable.ite (isOpen_lt continuous_const (scale_continuous t)).measurableSet
    ((Complex.continuous_ofReal.comp r).measurable.inv.smul q.measurable) measurable_const

variable {n : ℕ}

def transport (V : Config n) (t : ℝ) (U : Config n) : Config n :=
  fun i => move (U i) t * V i

theorem transport_measurable (V : Config n) (t : ℝ) :
    Measurable (transport V t) := by
  apply measurable_pi_lambda
  exact fun i => ((move_measurable t).comp (measurable_pi_apply i)).mul measurable_const

end ExactContacts.Radial
