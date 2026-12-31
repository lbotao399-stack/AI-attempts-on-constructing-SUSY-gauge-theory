import ChargeLimit.PlaquettePath

/-! Matrix convergence in the product of the strong dual topologies.
The entries use a common sequence and a common subtraction matrix. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {L : Regulators} {out : ι → Paper.Field}

theorem Sector.strong_iff (h : Sector L s out)
    (B : ℕ → Matrix ι ι ℂ) (D : Matrix ι ι Contact.Dual) :
    Tendsto (finitePart L out B) atTop (𝓝 D) ↔
      polynomial L B ∧ ∃ W : Matrix ι ι ℂ,
        Tendsto (fun r => amplitudes L s out r - B r) atTop (𝓝 W) ∧
        ∀ i j, D i j = W i j • delta := by
  rw [entries]
  constructor
  · intro hd
    have hh (i j : ι) := ((h.exact i j).strong_iff h.toScaling (fun r => B r i j)
      (D i j)).mp (hd i j)
    choose w hw he using (fun i j => (hh i j).2)
    exact ⟨fun i j => (hh i j).1,Matrix.of w,entries.mpr hw,he⟩
  rintro ⟨hb,W,hw,he⟩ i j
  exact ((h.exact i j).strong_iff h.toScaling (fun r => B r i j) (D i j)).mpr
    ⟨hb i j,W i j,entries.mp hw i j,he i j⟩

theorem Sector.unsubtracted (h : Sector L s out) (D : Matrix ι ι Contact.Dual) :
    Tendsto (correlations L out) atTop (𝓝 D) ↔
      ∃ W : Matrix ι ι ℂ, Tendsto (amplitudes L s out) atTop (𝓝 W) ∧
        ∀ i j, D i j = W i j • delta := by
  have hb : polynomial L (fun _ => (0 : Matrix ι ι ℂ)) := by
    intro i j
    exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  have he : finitePart L out (fun _ => (0 : Matrix ι ι ℂ)) = correlations L out := by
    funext r
    ext i j : 1
    change correlations L out r i j - (0:ℂ) • delta = _
    apply ContinuousLinearMap.ext
    intro f
    change correlations L out r i j f - (0:ℂ) * delta f = _
    rw [zero_mul,sub_zero]
  have ht := h.strong_iff (fun _ => (0 : Matrix ι ι ℂ)) D
  rwa [he,and_iff_right hb,show (fun r => amplitudes L s out r - 0) =
    amplitudes L s out from funext fun _ => sub_zero _] at ht

theorem Sector.cauchy_iff (h : Sector L s out) (B : ℕ → Matrix ι ι ℂ) :
    (∀ i j f, CauchySeq fun r => finitePart L out B r i j f) ↔
      ∃ D, Tendsto (finitePart L out B) atTop (𝓝 D) := by
  constructor
  · intro hc
    have hh (i j : ι) := ((h.exact i j).cauchy_iff h.toScaling
      (fun r => B r i j)).mp (hc i j)
    choose w hw using (fun i j => cauchySeq_tendsto_of_complete (hh i j).2)
    exact ⟨Matrix.of fun i j => w i j • delta,(h.strong_iff _ _).mpr
      ⟨fun i j => (hh i j).1,Matrix.of w,entries.mpr hw,fun _ _ => rfl⟩⟩
  rintro ⟨D,hd⟩ i j f
  exact (value_tendsto (entries.mp hd i j) f).cauchySeq

end ChargeLimit.Plaquette
