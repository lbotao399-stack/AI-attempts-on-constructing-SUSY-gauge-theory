import TargetReconstruction.Periodic.Nodes

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Cell
open Function

variable {Λ : Type}

theorem mirror_mirror (μ : Fin 4) (x : Space) : mirror μ (mirror μ x) = x := by
  ext ν
  simp only [mirror_apply]
  split <;> simp

theorem mirrorT_mirrorT (μ : Fin 4) (f : Test) : mirrorT μ (mirrorT μ f) = f := by
  ext x; show star (star (f (mirror μ (mirror μ x)))) = f x
  rw [mirror_mirror, star_star]

theorem shift_supp {v : Space} {f : Test} {x : Space} (h : x ∈ tsupport (shift v f)) : x - v ∈ tsupport f := by
  have : tsupport (shift v f) ⊆ (fun x => x - v) ⁻¹' tsupport f :=
    closure_minimal (fun x hx => subset_tsupport _ hx) ((isClosed_tsupport _).preimage (by fun_prop))
  exact this h

theorem mirrorT_supp {μ : Fin 4} {f : Test} {x : Space} (h : x ∈ tsupport (mirrorT μ f)) : mirror μ x ∈ tsupport f := by
  have : tsupport (mirrorT μ f) ⊆ mirror μ ⁻¹' tsupport f := by
    refine closure_minimal (fun x hx => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (mirror μ).continuous)
    intro h0
    apply hx
    show star (f (mirror μ x)) = 0
    rw [h0, star_zero]
  exact this h

theorem shift_norm (v : Space) (f : Test) (n : ℕ) :
    SchwartzMap.seminorm ℂ 0 n (shift v f) ≤ SchwartzMap.seminorm ℂ 0 n f := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (apply_nonneg _ _) fun x => ?_
  have : iteratedFDeriv ℝ n (shift v f) x = iteratedFDeriv ℝ n f (x - v) := iteratedFDeriv_comp_sub n v x
  rw [this]
  simpa using SchwartzMap.le_seminorm ℂ 0 n f (x - v)

theorem mirrorT_norm (μ : Fin 4) (f : Test) (n : ℕ) :
    SchwartzMap.seminorm ℂ 0 n (mirrorT μ f) ≤ SchwartzMap.seminorm ℂ 0 n f := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (apply_nonneg _ _) fun x => ?_
  have h1 : iteratedFDeriv ℝ n (mirrorT μ f) x = iteratedFDeriv ℝ n (Complex.conjLIE ∘ (f ∘ mirror μ)) x := rfl
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simpa using SchwartzMap.le_seminorm ℂ 0 n f (mirror μ x)

/-- The supports have distance at least `ε`. -/
def Sep (ε : ℝ) (p q : (Λ × Test)) : Prop := ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, ε ≤ ‖x - y‖

theorem Sep.symm {ε : ℝ} {p q : (Λ × Test)} (h : Sep ε p q) : Sep ε q p := fun x hx y hy => by
  rw [norm_sub_rev]; exact h y hy x hx

def shiftM (v : Space) (p : (Λ × Test)) : (Λ × Test) := (p.1, shift v p.2)
def reflM (θ : Fin 4 → Λ → Λ) (μ : Fin 4) (p : (Λ × Test)) : (Λ × Test) := (θ μ p.1, mirrorT μ p.2)

/-- The reflection of a word: reflected labels and test functions, in the original order. -/
def reflW (θ : Fin 4 → Λ → Λ) (μ : Fin 4) (w : Word Λ) : Word Λ := w.map (reflM θ μ)

/-- Words of at most `k` fields with labels in `𝓥`, supports in `S` with mutual distance `ε`, and test functions
with derivatives through order `r` bounded by 1. -/
structure UnitWord (𝓥 : Finset Λ) (k r : ℕ) (ε : ℝ) (S : Set Space) (w : Word Λ) : Prop where
  len : w.length ≤ k
  label : ∀ p ∈ w, p.1 ∈ 𝓥
  supp : ∀ p ∈ w, tsupport p.2 ⊆ S
  norm : ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1
  sep : w.Pairwise (Sep ε)

namespace UnitWord
variable {𝓥 : Finset Λ} {k r r' : ℕ} {ε : ℝ} {S S' : Set Space} {w : Word Λ}

theorem nil : UnitWord 𝓥 k r ε S [] := ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem mono (h : UnitWord 𝓥 k r ε S w) (hr : r' ≤ r) (hS : S ⊆ S') : UnitWord 𝓥 k r' ε S' w :=
  ⟨h.len, h.label, fun p hp => (h.supp p hp).trans hS, fun p hp j hj => h.norm p hp j (hj.trans hr), h.sep⟩

theorem shift (h : UnitWord 𝓥 k r ε S w) (v : Space) (hS : ∀ x, x - v ∈ S → x ∈ S') :
    UnitWord 𝓥 k r ε S' (w.map (shiftM v)) where
  len := by simpa using h.len
  label p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.label q hq
  supp p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hS x (h.supp q hq (shift_supp hx))
  norm p hp j hj := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (shift_norm v q.2 j).trans (h.norm q hq j hj)
  sep := by
    rw [List.pairwise_map]
    refine h.sep.imp fun {p q} hpq x hx y hy => ?_
    simpa using hpq _ (shift_supp hx) _ (shift_supp hy)

theorem refl {θ : Fin 4 → Λ → Λ} {μ : Fin 4} (h : UnitWord 𝓥 k r ε S w) (hθ : ∀ V ∈ 𝓥, θ μ V ∈ 𝓥)
    (hS : ∀ x, mirror μ x ∈ S → x ∈ S') : UnitWord 𝓥 k r ε S' (reflW θ μ w) where
  len := by simpa [reflW] using h.len
  label p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hθ _ (h.label q hq)
  supp p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hS x (h.supp q hq (mirrorT_supp hx))
  norm p hp j hj := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (mirrorT_norm μ q.2 j).trans (h.norm q hq j hj)
  sep := by
    unfold reflW
    rw [List.pairwise_map]
    refine h.sep.imp fun {p q} hpq x hx y hy => ?_
    have := hpq _ (mirrorT_supp hx) _ (mirrorT_supp hy)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at this

end UnitWord

theorem reflW_reflW {θ : Fin 4 → Λ → Λ} {μ : Fin 4} {w : Word Λ} (h : ∀ p ∈ w, θ μ (θ μ p.1) = p.1) :
    reflW θ μ (reflW θ μ w) = w := by
  unfold reflW
  rw [List.map_map]
  refine (List.map_congr_left fun p hp => ?_).trans (List.map_id w)
  simp [reflM, mirrorT_mirrorT, h p hp]

theorem UnitWord.weaken {𝓥 : Finset Λ} {k r r' : ℕ} {ε ε' : ℝ} {S S' : Set Space} {w : Word Λ}
    (h : UnitWord 𝓥 k r ε S w) (hr : r' ≤ r) (hε : ε' ≤ ε) (hS : S ⊆ S') : UnitWord 𝓥 k r' ε' S' w :=
  { h.mono hr hS with sep := h.sep.imp fun hpq x hx y hy => hε.trans (hpq x hx y hy) }

theorem mirrorOf_list (θ : Fin 4 → Λ → Λ) (μ : Fin 4) (w : Word Λ) :
    List.Forall₂ (MirrorOf (θ μ) μ) w (reflW θ μ w) := by
  induction w with
  | nil => exact .nil
  | cons p w ih =>
    refine .cons ⟨rfl, fun x => ?_⟩ ih
    change mirrorT μ p.2 (mirror μ x) = _
    rw [mirrorT_apply, mirror_mirror]

theorem le_size {j r : ℕ} (hj : j ≤ r) (f : Test) :
    SchwartzMap.seminorm ℂ 0 j f ≤ size r f :=
  (Finset.le_sup (f := SchwartzMap.seminorm ℂ 0)
    (show j ∈ Finset.range (r + 1) by simp [hj])) f

end Cell
end
end TargetReconstruction.Periodic
