import ChargeLimit.FlatOriented
import ChargeLimit.MeasuredSign

/-! Flat Ward theorem on a measured, zero-energy extraction.
The separated norm and mixed tests can depend on the word. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {c d x y z : ℝ} {F : ℝ → ℝ → ℝ}
variable {T : ℝ → ℝ → ℝ} {V W : Fin 3 → Current} {a b : Fin 3 → ℝ}

def CurrentSides (n : ℕ) (P : ℝ → ℝ) : Prop :=
  ∃ (W : Fin 3 → Current) (b : Fin 3 → ℝ), P = sides (gradient fixed) W ∧
    ∀ i, Remote (W i) (1/2) (n-1) (b i)

lemma CurrentSides.estimate (u : CurrentSides n P) (hn : 0 < n) :
    ∃ J : ℝ, ∀ h ∈ Ioc (0:ℝ) 1, |Δ n h (trace 0 P) 0| ≤ J*h^n := by
  obtain ⟨W,b,rfl,hW⟩ := u
  refine ⟨∑ i, mass (gradient fixed i)*b i,fun h hh => ?_⟩
  have he := sides_primitive (side_local hW) hh
  rwa [Nat.sub_add_cancel hn] at he

/-- A scalar component of the action on one word. All data here
are Euclidean. The sphere containing the word and the growth order
may depend on that word. -/
def Thin (n : ℕ) (g₄ : Current) (d : ℝ) : Prop :=
  ∃ (K : ℕ) (ρ c L M : ℝ) (ψ : Profile) (G : Current) (F T : ℝ → ℝ → ℝ)
    (V : Fin 3 → Current) (a : Fin 3 → ℝ),
    0 ≤ c ∧ Average ψ ∧ TwoSided G K (3*radiusPower K n) ρ L M ∧
    (∀ i, Remote (V i) ρ (2*radiusPower K n) (a i)) ∧
    Oriented c ψ g₄ G F T ∧ Slab d ψ F T V

theorem Thin.zero (u : Thin n g₄ d) (h₀ : Separated n fixed g₄ P 0 C D)
    (q : Reflection (normalized fixed) g₄) (e : CurrentSides n P) : d = 0 := by
  obtain ⟨K,ρ,c,L,M,ψ,G,F,T,V,a,hc,hψ,hG,hV,hq,hs⟩ := u
  obtain ⟨J,hJ⟩ := e.estimate (by have := h₀.order; omega)
  have ha := current_estimate h₀ q fixed_shape hJ K
  have hb := hG.kernel.bound (power_pos K n) hψ.corr.1 hψ.corr.2
  exact mixed_ward (power_pos K n) (mul_nonneg (by norm_num) hc) ha hb
    (side_estimate hψ hV) (hq.polarized hs hψ h₀.inversion hG)

variable {E : ℕ → ℝ} {Y : ℕ → Measurements}

theorem measured (hM : Measured Y E g₄ P n C D) (hΦ : flux g₄ P = 0)
    (e : CurrentSides n P) (u : Thin n g₄ d) : d = 0 := by
  have he := hM.separated
  rw [hΦ] at he
  exact u.zero he hM.reflected e

theorem selected (hM : Measured Y E g₄ P n C D) (he : Tendsto E atTop (𝓝 0))
    (hα : ∃ K : ℝ, ∀ᶠ i in atTop, (Y i).coeff ≤ K)
    (e : CurrentSides n P) (u : Thin n g₄ d) : d = 0 :=
  measured hM (hM.zero he hα) e u

theorem complex_measured {z : ℂ} (hM : Measured Y E g₄ P n C D) (hΦ : flux g₄ P = 0)
    (e : CurrentSides n P) (hr : Thin n g₄ z.re) (hi : Thin n g₄ z.im) : z = 0 :=
  Complex.ext (measured hM hΦ e hr) (measured hM hΦ e hi)

end ChargeLimit.Flat
