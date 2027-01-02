import ExactContacts.WordLocal
import LatticeDag.Compact

/-!
# The literal ordered scalar defect with every ordinary candidate and complex offset
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open LatticeDag.Compact
variable {x : Site n} {P : Raw}

def defect (a : ℝ) (x : Site n) (P : Raw) (z : ℂ) (U : Config n) :=
  scalarPart (orderedTest a U x - polyAt a U x P) - z

theorem witness_error (hn : 4 ≤ n) (he : Even n) (ha : 0 < a) (β : ℝ)
    (x : Site n) (P : Raw) (z : ℂ) :
    ∃ U : Config n, 0 < gaugeDensity β U ∧
      a ^ (-7 : ℝ) * (2000000 / 1000002000001 : ℝ) ≤ ‖defect a x P z U‖ := by
  obtain ⟨U,h,t⟩ := obstruction hn he ha β x (P + algebraMap ℂ Raw z)
  refine ⟨U,h,?_⟩
  simpa only [map_add,map_sub,AlgHom.commutes,defect,sub_add_eq_sub_sub] using t

theorem read_formula (hn : 4 ≤ n) (ha : 0 < a)
    (x : Site n) (P : Raw) (z : ℂ) (U : Config n) :
    defect a x P z U =
    (scalarPart (polyAt a U x (crossedField 0 1 1 0)) -
      ((a ^ (-7 : ℝ) : ℝ) : ℂ) * ((3/4:ℂ) - (fourFaces U x 0 1:ℂ) / 16) * chargeSpin 1 0)
      - scalarPart (polyAt a U x P) - z := by
  rw [defect,orderedTest,ordered_singlet hn ha _ _ (by decide : (0:Fin 4) ≠ 1)]
  simp only [map_sub,map_smul,map_one,smul_eq_mul,mul_one]

theorem scalar_continuous (a : ℝ) (x : Site n) (P : Raw) :
    Continuous fun U => scalarPart (polyAt a U x P) := by
  have v (A : Config n → Obs n) (h : A ∈ Good n) :
      Continuous fun U => scalarPart (A U) := by
    induction h using Submodule.span_induction with
    | mem A b =>
      obtain ⟨c,p,w,rfl⟩ := b
      simp only [map_smul,smul_eq_mul]
      exact p.mul continuous_const
    | zero => simp; exact continuous_const
    | add A B _ _ h k =>
      simp only [Pi.add_apply,map_add]; exact h.add k
    | smul z A _ h =>
      simp only [Pi.smul_apply,map_smul,smul_eq_mul]; exact continuous_const.mul h
  exact v _ (good_poly a x P)

theorem defect_continuous (hn : 4 ≤ n) (ha : 0 < a) (x : Site n) (P : Raw) (z : ℂ) :
    Continuous (defect a x P z) := by
  have b (y : Site n) : Continuous (fun U => face U y 0 1) :=
    continuous_const.sub ((traceReal_continuous.comp (plaquette_continuous _ _ _)).pow 2)
  have c : Continuous (fun U => (fourFaces U x 0 1:ℂ)) :=
    Complex.continuous_ofReal.comp ((b _).add (b _) |>.add ((b _).add (b _)))
  rw [show defect a x P z = _ from funext (read_formula hn ha x P z)]
  exact (((scalar_continuous a x _).sub ((continuous_const.mul
    (continuous_const.sub (c.div_const _))).mul continuous_const)).sub
      (scalar_continuous a x P)).sub continuous_const

end ExactContacts.Fluctuation
