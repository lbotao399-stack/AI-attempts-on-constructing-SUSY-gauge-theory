import ResidualLaw.SeaHistorySpectrum
import ResidualLaw.SeaHistorySweep
import PositiveHistory.SeaChoice

/-! Measurable realization of both physical flags on arbitrary
measurable histories. Only the supported values enter the integral. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator)

open Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω]
    (links : Ω → r.gaugeConfig) (hl : Measurable links)


theorem sea_mass_active (t : ℝ) (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) :
    sea_mass_extension r t U = massive U t := by
  rw [sea_mass_extension,overlapExt_actual r U h]
  rfl

theorem sea_inverse_borel (t : ℝ) (i j : r.slots) :
    Measurable (fun U => (sea_mass_extension r t U)⁻¹ i j) := by
  have d : Continuous (sea_mass_extension r t) :=
    continuous_const.add (continuous_const.smul (overlapExt_continuous r))
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact d.matrix_det.measurable.inv.mul (d.matrix_adjugate.matrix_elem i j).measurable

include hl in
theorem sea_projector_borel (c : Ω → ℝ) (hc : Measurable c) (i j : r.slots) :
    Measurable (fun ω => bAtom r (links ω) ((c ω)^2) i j) := by
  have q : Measurable (fun ω =>
      entriesOf (gramExtension r (links ω) - (((c ω)^2:ℝ):ℂ) • 1)) := by
    apply measurable_pi_lambda
    intro a
    apply measurable_pi_lambda
    intro b
    have e := ((gram_extension_continuous r).matrix_elem a b).measurable.comp hl
    exact e.sub ((Complex.continuous_ofReal.measurable.comp (hc.pow_const 2)).mul
      (measurable_const (a := (1 : Op r.geometry.n) a b)))
  exact measurable_pi_iff.mp (measurable_pi_iff.mp (measurable_projector.comp q) i) j

theorem sea_history_vec {x : Ω → r.slots → ℂ} (hx : Measurable x)
    {A : Ω → Op r.geometry.n} (ha : ∀ i j, Measurable (fun ω => A ω i j)) :
    Measurable (fun ω => x ω ᵥ* A ω) :=
  measurable_pi_lambda _ fun i => Finset.measurable_sum univ fun j _ =>
    (measurable_pi_iff.mp hx j).mul (ha j i)

theorem sea_history_dot {x y : Ω → r.slots → ℂ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => x ω ⬝ᵥ y ω) :=
  Finset.measurable_sum univ fun i _ =>
    (measurable_pi_iff.mp hx i).mul (measurable_pi_iff.mp hy i)

def sea_read_extension (t : ℝ) (U : r.gaugeConfig) (c : ℝ) (k : Bool × Bool)
    (v u : r.slots → ℂ) : ℂ :=
  let x := v ᵥ* bAtom r U (c^2)
  let raw := ((x ᵥ* (sea_mass_extension r t U)⁻¹) ᵥ* (-charge)) ⬝ᵥ u
  let contact := (x ᵥ* (-charge)) ⬝ᵥ u
  if k.1 then (if k.2 then raw else raw - contact) else (if k.2 then contact else 0)

theorem sea_read_active (t : ℝ) (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0)
    (c : ℝ) (k : Bool × Bool) (v u : r.slots → ℂ) :
    sea_read_extension r t U c k v u = PositiveHistory.readBin U t c k v u := by
  simp only [sea_read_extension,PositiveHistory.readBin,PositiveHistory.binPair,
    PositiveHistory.rawPair,PositiveHistory.unitBin,sea_same_projector r U h,
    sea_mass_active r t U h,Matrix.vecMul_vecMul,mul_assoc]

include hl in
theorem sea_read_borel (t : ℝ) {c : Ω → ℝ} (hc : Measurable c)
    {k : Ω → Bool × Bool} (hk : Measurable k)
    {v u : Ω → r.slots → ℂ} (hv : Measurable v) (hu : Measurable u) :
    Measurable (fun ω => sea_read_extension r t (links ω) (c ω) (k ω) (v ω) (u ω)) := by
  have x := sea_history_vec r hv (sea_projector_borel r links hl c hc)
  have y := sea_history_vec r x (A := fun ω => (sea_mass_extension r t (links ω))⁻¹)
    (fun i j => (sea_inverse_borel r t i j).comp hl)
  have hC (i j : r.slots) : Measurable (fun _ : Ω => (-charge) i j) := measurable_const
  have raw := sea_history_dot r (sea_history_vec r y (A:=fun _ => -charge) hC) hu
  have ct := sea_history_dot r (sea_history_vec r x (A:=fun _ => -charge) hC) hu
  exact Measurable.ite (hk.fst (measurableSet_singleton true))
    (Measurable.ite (hk.snd (measurableSet_singleton true)) raw (raw.sub ct))
    (Measurable.ite (hk.snd (measurableSet_singleton true)) ct measurable_const)

#print axioms XuGap.sea_mass_active
#print axioms XuGap.sea_inverse_borel
#print axioms XuGap.sea_projector_borel
#print axioms XuGap.sea_history_vec
#print axioms XuGap.sea_history_dot
#print axioms XuGap.sea_read_extension
#print axioms XuGap.sea_read_active
#print axioms XuGap.sea_read_borel
end XuGap
