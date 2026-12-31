import ChargeLimit.AssemblyRows

/-! A chosen fit on a convergent row survives the countable
selection. Uniqueness here concerns only the Gram matrix read
from this row. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {Z : Grid} {z y w : ℂ} {B : TestFamily} {σ : ℕ → Stage}
open Period
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Period.Table α} {E : ℕ → ℝ}
open VacuumSign
variable {u v : ℕ → ℕ}

theorem Fit.retain (h : Fit (grid Z u) P (V ∘ u) B)
    (a : ReadsGram (entries (V ∘ u)) G) (hr : Retains u v) :
    Fit (grid Z v) P (V ∘ v) B := by
  obtain ⟨hs,o,hn,hf⟩ := h
  have b : ReadsGram (entries (V ∘ v)) G := a.retain (N := entries V) rfl hr
  refine ⟨(spin_iff b).mpr ((spin_iff a).mp hs),o,
    b.normalized_iff.mpr (a.normalized_iff.mp hn),?_⟩
  intro G' hg
  have he : G' = G := by
    ext1 x
    ext1 y
    exact tendsto_nhds_unique (hg x y) (b x y)
  subst G'
  obtain ⟨t,z,y,w,hk⟩ := hf G a
  exact ⟨t,z,y,w,fun l e => (hk l e).retain hr⟩

def Ready (Z : Grid) (P : Setup D) (V : Series D α) (E : ℕ → ℝ) (B : TestFamily) :=
  Certified P V E ∧ Fit Z P V B

lemma Ready.retain (h : Ready (grid Z u) P (V ∘ u) (E ∘ u) B) (hr : Retains u v) :
    Ready (grid Z v) P (V ∘ v) (E ∘ v) B := by
  obtain ⟨G,f,hg⟩ := h.1
  exact ⟨⟨G,f,hg.retain hr⟩,h.2.retain hg.form hr⟩

theorem Ready.ensemble (h : Ready Z P V E B) : ∃ M : Ensemble, Track (M.along Z) := by
  obtain ⟨G,f,hg⟩ := h.1
  exact h.2.ensemble hg

end ChargeLimit.Heat.Assembly
