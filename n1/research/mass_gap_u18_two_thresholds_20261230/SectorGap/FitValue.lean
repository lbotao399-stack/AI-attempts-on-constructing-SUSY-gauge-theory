import SectorGap.FitGrid

/-!
# Lifting the fitted field through a label map

Equality of the field readings is only used in a separated word.
The exponent, cutoff in the scale index and uniformity in the
compact set of centers are all preserved.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap.Xi

variable {L V : Type} {d : ℝ} {k : ℕ}

def mapWord (ρ : L → V) (l : Word L) : Word V :=
  l.map fun b => (ρ b.1,b.2)

theorem tests_mapWord (ρ : L → V) (l : Word L) : tests (mapWord ρ l) = tests l := by
  simp [tests,mapWord,Function.comp_def]

def pullback (ρ : L → V) (G : Words V) : Words L :=
  fun g l => G g (mapWord ρ l)

def value (G : Words V) (v w D : V) (g : Law) (l : Word V) (h₁ h₂ e : Test) : ℝ :=
  ‖G g ((v,h₁) :: (w,h₂) :: l) - G .A [(v,h₁),(w,h₂)] * G g l -
    G g ((D,e) :: l)‖

def Full (d : ℝ) (G : Words V) (r rate : ℕ → ℝ) (p : Profiles) (v w : V)
    (D : ℕ → V) : Prop :=
  ∀ g (l : Word V) (K : Set E4), IsCompact K → Law.sep d (tests l) g →
    g.clear d (tests l) K → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K, ∀ h₁ h₂ e : Test,
      Scaled (r j) z p.χ₁ h₁ → Scaled (r j) z p.χ₂ h₂ → Scaled (r j) z p.ψ e →
      value G v w (D j) g l h₁ h₂ e ≤ C * rate j

variable [AddCommGroup L] [Module ℂ L] {ρ : L → V} {G : Words V}

def LinearFront (d : ℝ) (F : Words L) : Prop :=
  ∀ g (l : Word L) e, Law.sep d (e :: tests l) g →
    ∃ A : L →ₗ[ℂ] ℂ, ∀ v, F g ((v,e) :: l) = A v

theorem at_field (lin : LinearFront d (pullback ρ G)) (v w : L) (x : Fin k → L)
    (c : Coeff k) {D : V} (repr : ρ (∑ i, c i • x i) = D)
    (s : Scene L d) (h₁ h₂ e : Test) (hs : s.law.sep d (e :: tests s.l)) :
    error (data (pullback ρ G) v w x s h₁ h₂ e) c =
      value G (ρ v) (ρ w) D s.law (mapWord ρ s.l) h₁ h₂ e := by
  obtain ⟨A,hA⟩ := lin _ _ _ hs
  have eq : predict (data (pullback ρ G) v w x s h₁ h₂ e) c =
      G s.law ((D,e) :: mapWord ρ s.l) := by
    rw [← repr]
    change (∑ i, pullback ρ G s.law ((x i,e) :: s.l) * c i) =
      pullback ρ G s.law ((∑ i, c i • x i,e) :: s.l)
    simp only [hA,map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [error,eq]
  rfl

variable {v w : L} {x : Fin k → L} {r rate : ℕ → ℝ} {p : Profiles}
  {c : ℕ → Coeff k} {D : ℕ → V}

theorem fit_value (onto : Function.Surjective (mapWord ρ))
    (lin : LinearFront d (pullback ρ G)) (repr : ∀ j, ρ (∑ i, c j i • x i) = D j)
    (hd : 0 < d) (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, 0 < r j) :
    Estimate d (pullback ρ G) r rate p v w x c ↔ Full d G r rate p (ρ v) (ρ w) D := by
  constructor
  · intro h g l K hc sep clear
    obtain ⟨l,rfl⟩ := onto l
    rw [tests_mapWord] at sep clear
    let s : Scene L d := ⟨g,l,K,hc,sep,clear⟩
    obtain ⟨C,hC⟩ := h s
    refine ⟨C,?_⟩
    filter_upwards [hC,ready hd hr hp s p] with j hj safe z hz h₁ h₂ e t₁ t₂ t₃
    have small := hj z hz h₁ h₂ e t₁ t₂ t₃
    rw [at_field lin v w x (c j) (repr j) s h₁ h₂ e (safe z hz _ _ _ t₁ t₂ t₃).field] at small
    exact small
  · intro h s
    obtain ⟨C,hC⟩ := h s.law (mapWord ρ s.l) s.K s.compact
      (by rw [tests_mapWord]; exact s.sep) (by rw [tests_mapWord]; exact s.clear)
    refine ⟨C,?_⟩
    filter_upwards [hC,ready hd hr hp s p] with j hj safe z hz h₁ h₂ e t₁ t₂ t₃
    rw [at_field lin v w x (c j) (repr j) s h₁ h₂ e (safe z hz _ _ _ t₁ t₂ t₃).field]
    exact hj z hz h₁ h₂ e t₁ t₂ t₃

#print axioms SectorGap.Fit.tests_mapWord
#print axioms SectorGap.Fit.at_field
#print axioms SectorGap.Fit.fit_value
end SectorGap.Fit
