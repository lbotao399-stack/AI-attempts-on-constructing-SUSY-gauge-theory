import LatticeDag.Ring
import SectorGap.AxisSpin

/-!
# The charge defect of the vector current is chiral

The charge on J̄ and the gamma trace suffice. None of the charge
hypotheses specify the action on R. No division by the anomaly
coefficient is needed.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Complex LatticeDag LatticeDag.Charges

variable {T : Theory} {ch : Module.End ℂ T.L}

theorem defect_chiral (v : CurrentVariationsT T) (c : Ring.ChargeSymmetry T ch)
    (h : ∀ μ α, ch (T.Jb μ α) = I • T.Jb μ α) (μ : Fin 4) (α : Fin 2) :
    T.δb α (ch (T.R μ) - T.R μ) = 0 := by
  let J (i a b : Fin 2) := T.bi (fun ν => T.Jb ν i) a b
  have eig (i a b) : ch (J i a b) = I • J i a b := by
    simp only [J, Theory.bi, map_sum, map_smul, h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have eq (a b) : T.δb α (T.bi T.R a b) =
      -J α a b + (2 / 3 : ℂ) • (J α a b - J b a α) := by
    unfold J
    rw [v.δbR, v.Jb_trace, smul_smul]
    ring_nf
  apply LocalStress.components (X := fun ν => T.δb α (ch (T.R ν) - T.R ν)) _ μ
  intro a b
  have d : T.δb α (ch (T.bi T.R a b) - T.bi T.R a b) = 0 := by
    rw [← smul_right_inj I_ne_zero, smul_zero, map_sub, smul_sub, ← c.δb, eq, map_add, map_neg, map_smul, map_sub,
      eig, eig, smul_add, smul_neg, smul_comm I (2/3 : ℂ), smul_sub I, sub_self]
  simpa only [Theory.bi, map_sum, map_smul, map_sub, smul_sub, Finset.sum_sub_distrib] using d

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.defect_chiral
