import ChargeLimit.VacuumLimit

/-! The same four-link real function is used on every square, for every period. The second argument is the cutoff weight in action units. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

abbrev Box := Fin 4 → Tree.Vec
abbrev Local := ℝ × Box

def link (v : Tree.Vec) := Tree.chart v 1

lemma scaled (v : Tree.Vec) (t : ℝ) : link (t • v) = Tree.chart v t := by
  simp only [link,Tree.chart,Tree.axis,Pi.smul_apply,smul_eq_mul,mul_one]
  simp only [mul_comm t]

@[simp] lemma link_zero : link 0 = 1 := by
  rw [← zero_smul ℝ (0:Tree.Vec),scaled]
  exact (Tree.realize _).1

lemma link_smooth : ContDiff ℝ 2 (fun v => (link v).val) := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun v : Tree.Vec => (Tree.axis i (v i) 1).val) := by
    have h0 := (Thermal.Model.arc_smooth i 1).comp (contDiff_apply ℝ ℝ i)
    simpa only [Function.comp_def,Tree.axis,mul_one,one_mul] using h0
  exact ((h 0).mul (h 1)).mul (h 2)

def loop (v : Box) := (link (v 0) * link (v 1)) * (link (v 2) * link (v 3))⁻¹
def trace (v : Box) := Force.tr (loop v)
def atom (c : SU2 → ℝ) (z : Local) :=
  4 * (1 - trace z.2 / 2) - z.1 * Real.log (c (loop z.2))

@[simp] lemma loop_zero : loop 0 = 1 := by simp [loop]

lemma trace_smooth : ContDiff ℝ 2 trace := by
  have h (i : Fin 4) : ContDiff ℝ 2 (fun v : Box => (link (v i)).val) :=
    link_smooth.comp (contDiff_apply ℝ _ i)
  exact Tree.realTrace.contDiff.comp (((h 0).mul (h 1)).mul
    ((starL' ℝ).contDiff.comp ((h 2).mul (h 3))))

lemma cutoff_smooth (hc : IsCutoff c) :
    ContDiff ℝ 2 (fun v => c (loop v)) := by
  obtain ⟨K⟩ := Force.collar hc
  simp only [K.eq]
  exact (K.smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))).comp trace_smooth

lemma smooth (hc : IsCutoff c) : ContDiffAt ℝ 2 (atom c) 0 := by
  have hp : c (loop (0:Local).2) ≠ 0 := by
    change c (loop 0) ≠ 0
    rw [loop_zero]
    exact hc.one.ne'
  exact (contDiffAt_const.mul (contDiffAt_const.sub
    ((trace_smooth.comp contDiff_snd).contDiffAt.div_const 2))).sub
    (contDiffAt_fst.mul (((cutoff_smooth hc).comp contDiff_snd).contDiffAt.log hp))

end ChargeLimit.Chart
