import ChargeLimit.ContactModerate

/-! Split the correction into a grid with the remaining amplitude
and a discretization error for the subtracted amplitude. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

variable {F : ι → Dual}

def remainder (n : ι → ℕ+) (u : ι → ℝ) (B : ι → ℂ) (r : ι) : Dual :=
  lift (Cubes.defect 1 (n r) (u r) (B r))

lemma Moderate.zero (hb : Moderate l n u B) (hs : Cubes.Scaling l n u) :
    Tendsto (remainder n u B) l (𝓝 0) := by
  obtain ⟨⟨m,hm⟩,⟨j,hj⟩⟩ := hb
  have he := lift.continuous.continuousAt.tendsto.comp (hs.fast 1 hm hj)
  rw [map_zero] at he
  exact he

lemma Exact.split (h : Exact l n u F A) (B : ι → ℂ) :
    Exact l n u (fun r => subtract F B r - remainder n u B r) (fun r => A r - B r) := by
  filter_upwards [h] with r hr
  intro f
  change (F r f - B r * delta f) -
    Cubes.defect 1 (n r) (u r) (B r) (Cubes.diagonal f) = _
  rw [hr,Cubes.defect_apply,Cubes.diagonal_integral,delta_apply]
  unfold trace
  ring

theorem Exact.limit (h : Exact l n u F A) (hs : Cubes.Scaling l n u) {b : ℂ}
    (hb : Tendsto A l (𝓝 b)) : Tendsto F l (𝓝 (b • delta)) := by
  refine (hs.along hb Cubes.diagonal).congr' ?_
  filter_upwards [h] with r hr
  apply ContinuousLinearMap.ext
  intro f
  rw [_root_.smul_apply,ContinuousLinearMap.comp_apply,Cubes.grid_apply,smul_eq_mul,hr]

theorem Exact.detect (h : Exact l n u F A) (hs : Cubes.Scaling l n u) {x : ℂ}
    (hx : Tendsto (fun r => F r Cubes.probe) l (𝓝 x)) :
    Tendsto A l (𝓝 (x / delta Cubes.probe)) := by
  have hg := hs.converges (Cubes.diagonal Cubes.probe)
  have he : delta Cubes.probe ≠ 0 := by rw [delta_apply]; exact Cubes.probe_detects
  change Tendsto _ _ (𝓝 (delta Cubes.probe)) at hg
  refine (hx.div hg he).congr' ?_
  filter_upwards [h,hg.eventually_ne he] with r hr hn
  exact (congrArg (· / Cubes.quadrature (n r) (u r) (Cubes.diagonal Cubes.probe))
    (hr Cubes.probe)).trans (mul_div_cancel_right₀ _ hn)

end ChargeLimit.Contact
