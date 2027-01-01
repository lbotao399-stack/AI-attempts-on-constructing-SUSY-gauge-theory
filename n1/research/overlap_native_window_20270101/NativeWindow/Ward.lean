import NativeWindow.Corr

/-! Pass the same scalar for every plateau and spectator word. Only the period threshold may depend on these fixed tests. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
open FieldNodes GoT.Theory LatticeGap.Xi
open NativeDelay (alphabet_cut)

def old (P : Programme) (p : Tendsto m atTop atTop) :
    Selection (program P m p).R ≃ Selection P.R :=
  (choices (alphabet_cut P.R p)).symm

theorem variation (p : Tendsto m atTop atTop) {R : Renormalization P.tr}
    {J : Fin 4 → Label} {δ : Module.End ℂ Label} (h : FluxIsVariation P R J δ) :
    FluxIsVariation (program P m p) (truncate R m) J δ := by
  intro s v g
  obtain ⟨c,a⟩ := h (old P p s) v g
  refine ⟨c,?_⟩
  intro F l k ε b
  have y : ∀ᶠ i in atTop, ∀ μ, ∀ N,
      corrAO (truncate R m) (s.p i) N ((J μ,partialT μ F) :: (v,g) :: l) =
      corrAO R (s.p i) N ((J μ,partialT μ F) :: (v,g) :: l) :=
    eventually_all.mpr fun μ => on_pair R p s.hp _
  filter_upwards [a F l k ε b,y,on_pair R p s.hp ((δ v,g) :: l),on_pair R p s.hp l]
    with i f x z w
  filter_upwards [f] with N u
  simp only [flux,x,z,w]
  exact u

theorem ward (p : Tendsto m atTop atTop) {R : Renormalization P.tr}
    {names : Names} (h : WardBesideHalf P R names) :
    WardBesideHalf (program P m p) (truncate R m) names :=
  fun α => variation p (h α)

end NativeWindow

#print axioms NativeWindow.variation
#print axioms NativeWindow.ward
