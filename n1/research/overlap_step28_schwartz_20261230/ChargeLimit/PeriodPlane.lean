import ChargeLimit.WordGram
import ChargeLimit.PeriodCompact

/-! On each fixed two-word plane the period must eventually be
large enough for reflection. It need not work at once for all
positive-time words. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}

def pair (x y : D) : (ℂ × ℂ) →ₗ[ℂ] D :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight x + (LinearMap.snd ℂ ℂ ℂ).smulRight y

def plane (G : Entries D) (x y : D) : Entries (ℂ × ℂ) :=
  (G.comp (pair x y)).compl₂ (pair x y)

lemma pair_fst (x y : D) : pair x y (1,0) = x := by simp [pair]
lemma pair_snd (x y : D) : pair x y (0,1) = y := by simp [pair]

lemma plane_length (G : Entries D) (x y : D) (a : ℂ × ℂ) :
    wordNorm (plane G x y) a = wordNorm G (pair x y a) := rfl

lemma plane_pair {x y : D} (h : Gram (plane G x y)) :
    star (G x y) = G y x ∧ 0 ≤ (G x x).re := by
  have ha := h.adjoint (1,0) (0,1)
  have hp := h.positive (1,0)
  simp only [plane,LinearMap.compl₂_apply,LinearMap.comp_apply,pair_fst,pair_snd] at ha hp
  exact ⟨ha,hp⟩

lemma plane_bound {x y : D} (h : Gram (plane G x y)) :
    ‖G x y‖ ≤ wordNorm G x * wordNorm G y := by
  let C := h.carrier
  have he := norm_inner_le_norm (𝕜 := ℂ) (C.eval (1,0)) (C.eval (0,1))
  rw [C.form,C.length,C.length,plane_length,plane_length] at he
  simpa only [plane,LinearMap.compl₂_apply,LinearMap.comp_apply,pair_fst,pair_snd] using he

lemma plane_add {x y : D} (h : Gram (plane G x y)) :
    wordNorm G (x+y) ≤ wordNorm G x + wordNorm G y := by
  let C := h.carrier
  have he := norm_add_le (C.eval (1,0)) (C.eval (0,1))
  rwa [← map_add,C.length,C.length,C.length,plane_length,plane_length,plane_length,
    map_add,pair_fst,pair_snd] at he

structure GramTest (M : ℕ → Entries D) (r : ℕ → D) : Prop where
  positive : ∀ x y, ∀ᶠ n in atTop, Gram (plane (M n) x y)
  bound : ∀ k, ∃ R : ℝ, ∀ᶠ n in atTop, wordNorm (M n) (r k) ≤ R
  dense : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ᶠ n in atTop, wordNorm (M n) (x - r k) < ε

namespace GramTest
variable (h : GramTest M r)
include h

lemma further (hi : StrictMono i) : GramTest (M ∘ i) r where
  positive x y := hi.tendsto_atTop.eventually (h.positive x y)
  bound k := let ⟨R,hR⟩ := h.bound k; ⟨R,hi.tendsto_atTop.eventually hR⟩
  dense x ε he := let ⟨k,hk⟩ := h.dense x ε he; ⟨k,hi.tendsto_atTop.eventually hk⟩

lemma upper (x : D) : ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, wordNorm (M n) x ≤ R := by
  obtain ⟨k,hk⟩ := h.dense x 1 one_pos
  obtain ⟨R,hR⟩ := h.bound k
  refine ⟨1 + |R|,by positivity,?_⟩
  filter_upwards [hk,hR,h.positive (x-r k) (r k)] with n hn hb hp
  have he := plane_add hp
  rw [sub_add_cancel] at he
  exact he.trans (add_le_add hn.le (hb.trans (le_abs_self _)))

lemma limited (x y : D) : Limited (fun n => M n x y) := by
  obtain ⟨R,hp,hR⟩ := h.upper x
  obtain ⟨T,ht,hT⟩ := h.upper y
  refine ⟨R*T,?_⟩
  filter_upwards [hR,hT,h.positive x y] with n hx hy hxy
  exact (plane_bound hxy).trans (mul_le_mul hx hy (Real.sqrt_nonneg _) hp.le)

end GramTest
end ChargeLimit.Heat.Period
