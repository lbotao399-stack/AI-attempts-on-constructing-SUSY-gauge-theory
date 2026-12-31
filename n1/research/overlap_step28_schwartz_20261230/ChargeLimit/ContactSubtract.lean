import ChargeLimit.ContactStrong

/-! General scalar subtraction. The reference subtraction is allowed
to diverge. Subtracting another diagonal distribution changes only
the finite part, exactly when the coefficient difference converges. -/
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

def subtract (F : ι → Dual) (A : ι → ℂ) (r : ι) : Dual := F r - A r • delta

variable {F : ι → Dual} {D : Dual}

lemma finite_part (h : Tendsto (subtract F A) l (𝓝 0)) {w : ℂ}
    (hw : Tendsto (fun r => A r - B r) l (𝓝 w)) :
    Tendsto (subtract F B) l (𝓝 (w • delta)) := by
  have he := h.add (hw.smul_const delta)
  rw [zero_add] at he
  refine he.congr fun r => ?_
  change F r - A r • delta + (A r - B r) • delta = F r - B r • delta
  apply ContinuousLinearMap.ext
  intro f
  simp only [_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  ring

lemma subtract_detect {x : ℂ} (h : Tendsto (subtract F A) l (𝓝 0))
    (he : Tendsto (fun r => subtract F B r Cubes.probe) l (𝓝 x)) :
    Tendsto (fun r => A r - B r) l (𝓝 (x / delta Cubes.probe)) := by
  have ht : Tendsto (fun r => subtract F A r Cubes.probe) l (𝓝 0) :=
    (show Continuous (fun D : Dual => D Cubes.probe) from
      continuous_eval_const _).continuousAt.tendsto.comp h
  have hn : delta Cubes.probe ≠ 0 := (delta_apply _).symm ▸ Cubes.probe_detects
  have hv := (he.sub ht).div_const (delta Cubes.probe)
  rw [sub_zero] at hv
  refine hv.congr fun r => ?_
  rw [div_eq_iff hn]
  simp only [subtract,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem classify_subtraction [l.NeBot] (h : Tendsto (subtract F A) l (𝓝 0)) (B : ι → ℂ)
    (D : Dual) :
    Tendsto (subtract F B) l (𝓝 D) ↔
      ∃ w, Tendsto (fun r => A r - B r) l (𝓝 w) ∧ D = w • delta := by
  constructor
  · intro hb
    have he := subtract_detect (x:=D Cubes.probe) (B:=B) h
      ((show Continuous (fun D : Dual => D Cubes.probe) from
        continuous_eval_const _).continuousAt.tendsto.comp hb)
    exact ⟨_,he,tendsto_nhds_unique hb (finite_part h he)⟩
  rintro ⟨w,hw,rfl⟩
  exact finite_part h hw

end ChargeLimit.Contact
