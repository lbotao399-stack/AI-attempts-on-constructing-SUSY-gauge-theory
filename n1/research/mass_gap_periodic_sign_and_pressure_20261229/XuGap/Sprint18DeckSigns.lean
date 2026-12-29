import XuGap.Sprint18SharedLift
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Group.Pi.Basic

/-!
Use the order of gamma in NativePTransitions947 and the initial-end
convention of the original Pair seam conversion. Elements of E index
stored positive links. A backwards step is Walk.rev, never a fresh read.
-/

namespace XuGap.Sprint18

abbrev Sheet := Fin 4 → ℤ

/-- The multiplication law is exactly NativePTransitionCocycle947.gamma_cocycle.
No commutation of the two fundamental generators is assumed. -/
structure Deck (G : Type*) [Group G] where
  γ : Sheet → G
  c : G
  central : ∀ u, Commute c u
  mul : ∀ k l, γ k * γ l = c ^ (k 0 * l 1) * γ (k + l)

variable {V : Type*} {E : V → V → Type*} {G : Type*} [Group G] {x y r : V}
variable (D : Deck G) (s : V → Sheet) (U : Field E G)

/-- Representative positive link with transition on its right. -/
def seam : Field E G := fun ⦃u v⦄ e => U e * D.γ (s v - s u)

/-- Literal untranslated base link moved to the actual covering sheet. -/
def cover : Field E G :=
  fun ⦃u _⦄ e => D.γ (s u) * U e * (D.γ (s u))⁻¹

def crossing (s : V → Sheet) : Field E ℤ :=
  fun ⦃u v⦄ _ => s u 0 * (s v - s u) 1

theorem seam_edge (e : E x y) :
    gauge (D.γ ∘ s) (seam D s U) e =
      D.c ^ (crossing s e) * cover D s U e := by
  have h := D.mul (s x) (s y - s x)
  rw [add_sub_cancel] at h
  have hc := ((D.central (cover D s U e)).zpow_left (crossing s e)).eq
  rw [hc]
  simp only [gauge, Function.comp_apply, cover, seam, crossing]
  calc
    _ = D.γ (s x) * U e * (D.γ (s x))⁻¹ *
      (D.γ (s x) * D.γ (s y - s x)) * (D.γ (s y))⁻¹ := by group
    _ = _ := by rw [h]; group

/-- Fundamental factor on a whole path, with chronology and orientation
preserved. A contractible word can have nontrivial central factor. -/
theorem seam_word (w : Walk E x y) :
    word (gauge (D.γ ∘ s) (seam D s U)) w =
      D.c ^ disp (crossing s) w * word (cover D s U) w := by
  induction w with
  | nil => simp [word, disp]
  | edge e => exact seam_edge D s U e
  | rev p ih =>
    rw [word, ih, mul_inv_rev, disp, zpow_neg, word]
    exact ((D.central (word (cover D s U) p)⁻¹).zpow_left _).inv_left.eq.symm
  | join p q hp hq =>
    rw [word, hp, hq, disp, zpow_add, word]
    have hh := ((D.central (word (cover D s U) p)).zpow_left
      (disp (crossing s) q)).eq
    rw [← mul_assoc, mul_assoc _ (word (cover D s U) p), ← hh]
    group

/-- Exact threshold for using the *uncorrected* representative seam
with the prescribed base frame. This tests every fundamental word. -/
theorem fixed_root_iff (T : Routes E r) :
    (∃ h : V → G, h r = D.γ (s r) ∧ cover D s U = gauge h (seam D s U)) ↔
    (∀ ⦃u v⦄ (e : E u v), D.c ^ disp (crossing s) (loopAt T e) = 1) := by
  rw [← based_iff T]
  have eq {u v} (e : E u v) :
      D.γ (s r) * based T (seam D s U) e * (D.γ (s r))⁻¹ =
        D.c ^ disp (crossing s) (loopAt T e) * based T (cover D s U) e := by
    have h := seam_word D s U (loopAt T e)
    rw [word_gauge] at h
    exact h
  constructor
  · intro he u v e
    have h := he e
    rw [eq e] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  · intro he u v e
    rw [eq e, he e, one_mul]

/-- Local re-expression of the genuine cover link in the representative
frame. This is a coordinate conversion before running the raw selector. -/
def corrected : Field E G :=
  fun ⦃_ _⦄ e => D.c ^ (-(crossing s e)) * seam D s U e

theorem corrected_ordinary :
    gauge (D.γ ∘ s) (corrected D s U) = cover D s U := by
  funext u v e
  have hc := ((D.central (D.γ (s u))).zpow_left (-(crossing s e))).eq
  calc
    _ = D.c ^ (-(crossing s e)) * gauge (D.γ ∘ s) (seam D s U) e := by
      simp only [gauge, corrected, Function.comp_apply]
      rw [← mul_assoc, ← hc]
      group
    _ = _ := by rw [seam_edge, zpow_neg, inv_mul_cancel_left]

/-- One site variable, shared by all overlapping choices and passes.
No smoothness or symmetry of the deterministic program is needed. -/
theorem corrected_program {Y : Type*} (run : Field E G → Y) (g : V → G) :
    run (gauge (fun v => g v * (D.γ (s v))⁻¹) (cover D s U)) =
      run (gauge g (corrected D s U)) := by
  rw [← corrected_ordinary D s U]
  apply congrArg run
  funext u v e
  simp only [gauge, Function.comp_apply]
  group

/-- The central factor drops out only after applying a representation
that kills it, such as the native donor adjoint. -/
theorem represented_word {H : Type*} [Group H] (ρ : G →* H) (hc : ρ D.c = 1)
    (w : Walk E x y) :
    ρ (D.γ (s x) * word (seam D s U) w * (D.γ (s y))⁻¹) =
      ρ (word (cover D s U) w) := by
  have h := seam_word D s U w
  rw [word_gauge] at h
  simp only [Function.comp_apply] at h
  rw [h, map_mul, map_zpow, hc, one_zpow, one_mul]

/-- Explicit corner obstruction. For the all-identity cover the seam
plaquette is c, which no choice of base conjugator can turn into 1. -/
theorem corner_obstruction (a b c : G) (hab : a * b = c * (b * a)) (hc : c ≠ 1) :
    a * b * a⁻¹ * b⁻¹ = c ∧
    ¬ ∃ k : G, a * b * a⁻¹ * b⁻¹ = k * 1 * k⁻¹ := by
  have h : a * b * a⁻¹ * b⁻¹ = c := by rw [hab]; group
  exact ⟨h, fun ⟨k, hk⟩ => hc (h.symm.trans (by simpa using hk))⟩

end XuGap.Sprint18

#print axioms XuGap.Sprint18.seam_edge
#print axioms XuGap.Sprint18.seam_word
#print axioms XuGap.Sprint18.fixed_root_iff
#print axioms XuGap.Sprint18.corrected_ordinary
#print axioms XuGap.Sprint18.corrected_program
#print axioms XuGap.Sprint18.represented_word
#print axioms XuGap.Sprint18.corner_obstruction
