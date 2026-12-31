import ChargeLimit.ContactSplit

/-! A moderate counterterm and convergence on a single compact test
suffice for a strong limit. -/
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

variable {F : ι → Dual} {w : ℂ}

lemma value_tendsto {D : Dual} (h : Tendsto F l (𝓝 D)) (f : 𝓢(Points 2,ℂ)) :
    Tendsto (fun r => F r f) l (𝓝 (D f)) :=
  (show Continuous (fun D : Dual => D f) from
    continuous_eval_const _).continuousAt.tendsto.comp h

theorem Exact.finite (h : Exact l n u F A) (hs : Cubes.Scaling l n u)
    (hb : Moderate l n u B) (hw : Tendsto (fun r => A r - B r) l (𝓝 w)) :
    Tendsto (subtract F B) l (𝓝 (w • delta)) := by
  have he := ((h.split B).limit hs hw).add (hb.zero hs)
  rw [add_zero] at he
  exact he.congr fun r => sub_add_cancel _ _

theorem Exact.extract (h : Exact l n u F A) (hs : Cubes.Scaling l n u)
    (hb : Moderate l n u B)
    (hw : Tendsto (fun r => subtract F B r Cubes.probe) l (𝓝 w)) :
    Tendsto (fun r => A r - B r) l (𝓝 (w / delta Cubes.probe)) := by
  have ht := hw.sub (value_tendsto (hb.zero hs) Cubes.probe)
  change Tendsto _ _ (𝓝 (w - 0)) at ht
  rw [sub_zero] at ht
  exact (h.split B).detect hs ht

theorem Exact.renormalized [l.NeBot] (h : Exact l n u F A) (hs : Cubes.Scaling l n u)
    (hb : Moderate l n u B) (D : Dual) :
    Tendsto (subtract F B) l (𝓝 D) ↔
      ∃ w, Tendsto (fun r => A r - B r) l (𝓝 w) ∧ D = w • delta := by
  constructor
  · intro hd
    have he := h.extract hs hb (value_tendsto hd Cubes.probe)
    exact ⟨_,he,tendsto_nhds_unique hd (h.finite hs hb he)⟩
  rintro ⟨w,hw,rfl⟩
  exact h.finite hs hb hw

end ChargeLimit.Contact
