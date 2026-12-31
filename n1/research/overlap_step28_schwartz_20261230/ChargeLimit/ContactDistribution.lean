import ChargeLimit.ContactScale
import ChargeLimit.CubeLimits
import ChargeLimit.CubeProbe

/-! An exact test for the existence and value of a distributional
limit of this channel. The compact probe is fixed once and for all. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

def trace (f : 𝓢(Points 2,ℂ)) : ℂ := ∫ y : Paper.Space, f (fun _ => y)

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4}

structure Protected (l : Filter ι) (n : ι → ℕ+) (u : ι → ℝ) (c : SU2 → ℝ) : Prop
    extends Cubes.Scaling l n u where
  cutoff : IsCutoff c
  window : ∀ᶠ r in l, IndexWindow (n r) c

def sequence (n : ι → ℕ+) (u β : ι → ℝ) (c : SU2 → ℝ) (z : ι → ℂ)
    (i k : Fin 4) (f : 𝓢(Points 2,ℂ)) (r : ι) :=
  latticeCorrelation (N:=n r) (u r) (β r) c (z r • (1 : MatrixZ)) (doublet i k) f

def weight (n : ι → ℕ+) (u β : ι → ℝ) (c : SU2 → ℝ) (z : ι → ℂ)
    (i k : Fin 4) (r : ι) := amplitude (n r) (u r) (β r) c (z r) i k

variable (h : Protected l n u c)
include h

theorem Protected.distribution {b : ℂ}
    (hb : Tendsto (weight n u β c z i k) l (𝓝 b)) (f : 𝓢(Points 2,ℂ)) :
    Tendsto (sequence n u β c z i k f) l (𝓝 (b * trace f)) := by
  have hv := h.converges (Cubes.diagonal f)
  rw [Cubes.diagonal_integral] at hv
  refine (hb.mul hv).congr' ?_
  filter_upwards [h.window] with r hr
  exact (scaled h.cutoff hr _ _ _ _ _ _).symm

theorem Protected.detect {f : 𝓢(Points 2,ℂ)} (hf : trace f ≠ 0) {b : ℂ}
    (hb : Tendsto (sequence n u β c z i k f) l (𝓝 b)) :
    Tendsto (weight n u β c z i k) l (𝓝 (b / trace f)) := by
  have hv := h.converges (Cubes.diagonal f)
  rw [Cubes.diagonal_integral] at hv
  refine (hb.div hv hf).congr' ?_
  filter_upwards [h.window,hv.eventually_ne hf] with r hr hn
  exact (congrArg (· / Cubes.quadrature (n r) (u r) (Cubes.diagonal f))
    (scaled (N:=n r) h.cutoff hr (u r) (β r) (z r) i k f)).trans
      (mul_div_cancel_right₀ _ hn)

theorem Protected.iff (β : ι → ℝ) (z : ι → ℂ) (i k : Fin 4) :
    (∃ b, Tendsto (weight n u β c z i k) l (𝓝 b)) ↔
      ∀ f, ∃ b, Tendsto (sequence n u β c z i k f) l (𝓝 b) := by
  constructor
  · rintro ⟨b,hb⟩ f
    exact ⟨_,h.distribution hb f⟩
  intro g
  obtain ⟨b,hb⟩ := g Cubes.probe
  exact ⟨_,h.detect Cubes.probe_detects hb⟩

theorem Protected.probe_iff (β : ι → ℝ) (z : ι → ℂ) (i k : Fin 4) :
    (∃ b, Tendsto (sequence n u β c z i k Cubes.probe) l (𝓝 b)) ↔
      ∀ f, ∃ b, Tendsto (sequence n u β c z i k f) l (𝓝 b) := by
  constructor
  · rintro ⟨b,hb⟩
    exact (h.iff β z i k).mp ⟨_,h.detect Cubes.probe_detects hb⟩
  exact fun g => g Cubes.probe

end ChargeLimit.Contact
