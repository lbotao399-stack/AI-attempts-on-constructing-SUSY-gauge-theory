import ChargeLimit.FlatMeasured

/-! Recovering the slab identity from the same smooth time bands
as in the flux sign theorem. The spatial faces already include
both time directions. -/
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

def faceRead (ψ : Profile) (V : Fin 3 → Current) (R : ℝ) :=
  sides (fun i => weight (face ψ i) R) V

/-- The temporal part is minus the edge reading of F minus T.
The side part uses the sum of the positive and negative time faces. -/
def WeakSlab (d : ℝ) (ψ : Profile) (F T : ℝ → ℝ → ℝ) (V : Fin 3 → Current) :=
  ∀ᶠ R in atTop, ∀ a b : ℝ, 0 < a → a < b → d =
    -edge (F R - T R) a b +
      ∫ u in (0:ℝ)..b, faceRead ψ V R u * shelf a b u

lemma from_bands (hf : ContinuousOn f (Ioi 0)) (hp : Continuous P)
    (he : ∀ a b : ℝ, 0 < a → a < b →
      d = -edge f a b + ∫ u in (0:ℝ)..b, P u * shelf a b u)
    (ht : 0 < t) : d = f t + trace 0 P t := by
  have hq : Shells f (-P) (2*d) := by
    refine ⟨hf,hp.neg,fun a b ha hab => ?_⟩
    simp only [response,Pi.neg_apply,neg_mul,intervalIntegral.integral_neg]
    linarith only [he a b ha hab]
  have hu := hq.readout ht
  simp only [trace,Pi.neg_apply,intervalIntegral.integral_neg] at hu ⊢
  linarith only [hu]

theorem WeakSlab.strong (u : WeakSlab d ψ F T V) (v : Average ψ)
    (q : Oriented c ψ g₄ G F T) (e : ∀ i, Remote (V i) ρ m (a i)) :
    Slab d ψ F T V := by
  filter_upwards [u,q,large_band (face_annular v) e (by norm_num)] with R hu hq hb
  exact fun t ht => from_bands (hq.1.mixed.sub hq.2.mixed)
    (sides_cont hb) hu ht

def TestedWord (n : ℕ) (g₄ : Current) (d : ℝ) : Prop :=
  ∃ (K : ℕ) (ρ c L M : ℝ) (ψ : Profile) (G : Current) (F T : ℝ → ℝ → ℝ)
    (V : Fin 3 → Current) (a : Fin 3 → ℝ),
    0 ≤ c ∧ Average ψ ∧ TwoSided G K (3*radiusPower K n) ρ L M ∧
    (∀ i, Remote (V i) ρ (2*radiusPower K n) (a i)) ∧
    Oriented c ψ g₄ G F T ∧ WeakSlab d ψ F T V

lemma TestedWord.thin (h₀ : TestedWord n g₄ d) : Thin n g₄ d := by
  obtain ⟨K,ρ,c,L,M,ψ,G,F,T,V,a,hc,hψ,hG,hV,hq,hs⟩ := h₀
  exact ⟨K,ρ,c,L,M,ψ,G,F,T,V,a,hc,hψ,hG,hV,hq,hs.strong hψ hq hV⟩

theorem TestedWord.vanish {Y : ℕ → Measurements} {E : ℕ → ℝ}
    (u : TestedWord n g₄ d) (hM : Measured Y E g₄ P n C D)
    (hΦ : flux g₄ P = 0) (e : CurrentSides n P) : d = 0 :=
  measured hM hΦ e u.thin

def Components (n : ℕ) (g₄ : Current) (z : ℂ) : Prop :=
  TestedWord n g₄ z.re ∧ TestedWord n g₄ z.im

theorem Components.vanish {Y : ℕ → Measurements} {E : ℕ → ℝ} {z : ℂ}
    (u : Components n g₄ z) (hM : Measured Y E g₄ P n C D)
    (hΦ : flux g₄ P = 0) (e : CurrentSides n P) : z = 0 :=
  complex_measured hM hΦ e u.1.thin u.2.thin

end ChargeLimit.Flat
