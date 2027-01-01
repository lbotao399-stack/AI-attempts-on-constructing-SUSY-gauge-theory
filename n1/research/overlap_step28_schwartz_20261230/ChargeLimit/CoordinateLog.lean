import ChargeLimit.CoordinateLocal

/-! A genuine group neighborhood, with analytic ambient readout, for the specific ordered Pauli chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open scoped ContDiff

def ambient (M : Mat) := back (probe M)
def log (g : SU2) := ambient g.val

@[simp] lemma log_one : log 1 = 0 := by
  change back (probe 1) = 0
  rw [unity,zero]

lemma ambient_smooth : ContDiffAt ℝ ω ambient 1 := by
  have h : ContDiffAt ℝ ω back (probe 1) := by rw [unity]; exact analytic
  exact h.comp 1 probe.contDiff.contDiffAt

lemma continuous : ContinuousAt log 1 :=
  ambient_smooth.continuousAt.comp (f:=fun g : SU2 => g.val) (x:=(1:SU2)) continuous_subtype_val.continuousAt

lemma link_continuous : Continuous link :=
  continuous_induced_rng.mpr link_smooth.continuous

lemma north : ∀ᶠ g in 𝓝 (1:SU2), hemisphere g := by
  have h : Continuous (fun g : SU2 => (g.val 0 0).re) :=
    Complex.continuous_re.comp ((cell 0).continuous.comp continuous_subtype_val)
  have h0 : 0 < ((1:SU2).val 0 0).re := by
    change 0 < ((1:Mat) 0 0).re
    simp
  exact h.continuousAt.eventually (lt_mem_nhds h0)

lemma read_link : ∀ᶠ v in 𝓝 (0:Vec), log (link v) = v := left

lemma link_read : ∀ᶠ g in 𝓝 (1:SU2), link (log g) = g := by
  have ht : Tendsto (fun g : SU2 => probe g.val) (𝓝 1) (𝓝 0) := by
    have hh := (probe.continuous.comp (continuous_subtype_val (p:=fun x : Mat => x ∈ SU2))).tendsto
      (1:SU2)
    rw [Function.comp_apply,show (1:SU2).val = (1:Mat) from rfl,unity] at hh
    exact hh
  have hl : Tendsto (fun g => link (log g)) (𝓝 1) (𝓝 1) := by
    have h := link_continuous.continuousAt.comp continuous
    have he := h.tendsto
    rw [Function.comp_apply,log_one,link_zero] at he
    exact he
  filter_upwards [hl.eventually north,north,ht.eventually right] with g ha hb he
  exact injective ha hb he

theorem genuine :
    (∀ᶠ v in 𝓝 (0:Vec), log (link v) = v) ∧
    (∀ᶠ g in 𝓝 (1:SU2), link (log g) = g) ∧ ContDiffAt ℝ ω ambient 1 :=
  ⟨read_link,link_read,ambient_smooth⟩

end Coordinates

end ChargeLimit.Chart
