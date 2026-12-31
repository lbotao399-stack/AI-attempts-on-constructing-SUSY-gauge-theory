import ChargeLimit.ContactChannel
import ChargeLimit.CubeStrong

/-! Exact classification in the strong dual. A scalar limit on one
probe suffices for uniformity on bounded sets of joint tests. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

abbrev Dual := 𝓢(Points 2,ℂ) →L[ℂ] ℂ

def delta : Dual := (Cubes.integrate 1).comp Cubes.diagonal

theorem delta_apply (f : 𝓢(Points 2,ℂ)) : delta f = trace f :=
  Cubes.diagonal_integral f

lemma delta_ne : delta ≠ 0 := by
  intro h
  exact Cubes.probe_detects ((delta_apply Cubes.probe).symm.trans (by rw [h]; rfl))

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4}

def distributionAt (n : ι → ℕ+) (u β : ι → ℝ) (c : SU2 → ℝ) (z : ι → ℂ)
    (i k : Fin 4) (r : ι) : Dual :=
  Regulators.functional ⟨c,fun _ => n r,fun _ => u r,fun _ => β r,
    fun _ => z r • (1:MatrixZ)⟩ (doublet i k) 0

lemma distributionAt_apply (f : 𝓢(Points 2,ℂ)) (r : ι) :
    distributionAt n u β c z i k r f = sequence n u β c z i k f r := rfl

theorem Protected.strong (h : Protected l n u c) {w : ℂ}
    (hb : Tendsto (weight n u β c z i k) l (𝓝 w)) :
    Tendsto (distributionAt n u β c z i k) l (𝓝 (w • delta)) := by
  refine (h.along hb Cubes.diagonal).congr' ?_
  filter_upwards [h.window] with r hr
  apply ContinuousLinearMap.ext
  intro f
  rw [_root_.smul_apply,ContinuousLinearMap.comp_apply,Cubes.grid_apply,
    smul_eq_mul,distributionAt_apply]
  exact (scaled h.cutoff hr _ _ _ _ _ _).symm

theorem Protected.classify [l.NeBot] (h : Protected l n u c) (D : Dual) :
    Tendsto (distributionAt n u β c z i k) l (𝓝 D) ↔
      ∃ w, Tendsto (weight n u β c z i k) l (𝓝 w) ∧ D = w • delta := by
  constructor
  · intro hb
    have hv : Tendsto (sequence n u β c z i k Cubes.probe) l (𝓝 (D Cubes.probe)) :=
      (show Continuous (fun D : Dual => D Cubes.probe) from
        continuous_eval_const _).continuousAt.tendsto.comp hb
    have he := h.detect Cubes.probe_detects hv
    exact ⟨_,he,tendsto_nhds_unique hb (h.strong he)⟩
  rintro ⟨w,hw,rfl⟩
  exact h.strong hw

theorem Channel.strong {L : Regulators} {b : ℕ → ℂ} (h : Channel L i k b)
    {w : ℂ} (hw : Tendsto b atTop (𝓝 w)) :
    Tendsto (L.functional (doublet i k)) atTop (𝓝 (w • delta)) := by
  have hs : Cubes.Scaling atTop L.N L.a :=
    ⟨Eventually.of_forall h.scales.positive,h.scales.spacing,h.scales.period⟩
  apply (hs.along hw Cubes.diagonal).congr
  intro r
  apply ContinuousLinearMap.ext
  intro f
  rw [_root_.smul_apply,ContinuousLinearMap.comp_apply,Cubes.grid_apply,smul_eq_mul]
  exact (h.samples f r).symm

end ChargeLimit.Contact
