import SectorGap.FitValue

/-!
# The two estimates of LatticeGap.Xi.CommonExpansion

We record exactly the two branches of that definition for a fixed pair
and fixed profiles, writing the common power of r as rate. The same
field appears in both. Scaled test functions are unique pointwise.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap.Xi

variable {V : Type}

def laws (ω ν : Word V → ℂ) : Words V
  | .A => ω
  | .P => ν

def Branch (d : ℝ) (ω ν : Word V → ℂ) (r rate : ℕ → ℝ)
    (p : Profiles) (v w : V) (D : ℕ → V) : Prop :=
  ∀ h₁ h₂ e : ℕ → E4 → Test, (∀ j z, Scaled (r j) z p.χ₁ (h₁ j z)) →
    (∀ j z, Scaled (r j) z p.χ₂ (h₂ j z)) → (∀ j z, Scaled (r j) z p.ψ (e j z)) →
    ∀ (l : Word V) (K : Set E4), IsCompact K →
      (SepA (tests l) → (∀ f ∈ tests l, Disjoint K (tsupport f)) →
        ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
          ‖ω ((v,h₁ j z) :: (w,h₂ j z) :: l) - ω [(v,h₁ j z),(w,h₂ j z)] * ω l -
            ω ((D j,e j z) :: l)‖ ≤ C * rate j) ∧
      (SepP d (tests l) → K ⊆ cube d →
        (∀ f ∈ tests l, ∀ x ∈ K, ∀ y ∈ tsupport f, Apart d x y) →
        ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
          ‖ν ((v,h₁ j z) :: (w,h₂ j z) :: l) - ω [(v,h₁ j z),(w,h₂ j z)] * ν l -
            ν ((D j,e j z) :: l)‖ ≤ C * rate j)

variable {d : ℝ} {ω ν : Word V → ℂ} {r rate : ℕ → ℝ}
  {p : Profiles} {v w : V} {D : ℕ → V}

theorem Full.branch (h : Full d (laws ω ν) r rate p v w D) :
    Branch d ω ν r rate p v w D := by
  intro h₁ h₂ e t₁ t₂ t₃ l K hK
  constructor
  · intro sep clear
    obtain ⟨C,hC⟩ := h .A l K hK sep (clear_A.mpr clear)
    exact ⟨C,hC.mono fun j hj z hz => hj z hz _ _ _ (t₁ j z) (t₂ j z) (t₃ j z)⟩
  · intro sep inc clear
    obtain ⟨C,hC⟩ := h .P l K hK sep (clear_P.mpr ⟨inc,clear⟩)
    exact ⟨C,hC.mono fun j hj z hz => hj z hz _ _ _ (t₁ j z) (t₂ j z) (t₃ j z)⟩

theorem Branch.full (h : Branch d ω ν r rate p v w D)
    (make : ∀ (χ : Test) j z, ∃ h : Test, Scaled (r j) z χ h) :
    Full d (laws ω ν) r rate p v w D := by
  choose f hf using make
  intro g l K hK sep clear
  have a := h (f p.χ₁) (f p.χ₂) (f p.ψ) (hf _) (hf _) (hf _) l K hK
  have b : ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      value (laws ω ν) v w (D j) g l (f p.χ₁ j z) (f p.χ₂ j z) (f p.ψ j z) ≤ C * rate j := by
    cases g with
    | A => exact a.1 sep (clear_A.mp clear)
    | P => exact a.2 sep (clear_P.mp clear).1 (clear_P.mp clear).2
  obtain ⟨C,hC⟩ := b
  refine ⟨C,?_⟩
  filter_upwards [hC] with j hj z hz h₁ h₂ e t₁ t₂ t₃
  rw [scaled_unique t₁ (hf _ _ _),scaled_unique t₂ (hf _ _ _),scaled_unique t₃ (hf _ _ _)]
  exact hj z hz

#print axioms SectorGap.Fit.Full.branch
#print axioms SectorGap.Fit.Branch.full
end SectorGap.Fit
