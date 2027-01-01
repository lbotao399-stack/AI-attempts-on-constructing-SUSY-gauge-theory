import NativeWindow.Fixed

/-! Restricting the conclusions back to bounded weights recovers the original readings with no change in the derivative order. -/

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
variable {G : Set Label} {z z' : NativeDelay.Scalar}

theorem needed (p : Tendsto m atTop atTop)
    (h : ContactIsLowerN G (truncate R m) (scalar m z) (truncate R' m) (scalar m z')) :
    ∃ r : Finset Label → ℕ → ℕ,
      ∀ d, ∀ᶠ i in atTop, BridgeAt G R z R' z' (fun _ => r) d i := by
  obtain ⟨r,a⟩ := h
  refine ⟨r,fun d => ?_⟩
  filter_upwards [a,p.eventually (eventually_ge_atTop d)] with i k e
  intro A n δ M η u s t g
  filter_upwards [k A n δ M η s t g] with N q
  intro w v
  have b := q w v
  rw [cut_plain,cut_ordered,fixed (fun x l => u _ (v.label x l)) e] at b
  exact b

theorem row_needed (p : Tendsto m atTop atTop) (a : Respect D)
    (h : ReflectionPositiveO (notes D m)) (d : ℕ) :
    ∀ᶠ i in atTop, PositiveAt D d i := by
  filter_upwards [h,p.eventually (eventually_ge_atTop d)] with i k e
  intro μ δ t n w u s c η g
  filter_upwards [k μ δ t n w s c η g] with N q
  have b (j : Fin n) := fixed (u j) e
  simp only [reflected a,b] at q
  exact q

end NativeWindow

#print axioms NativeWindow.needed
#print axioms NativeWindow.row_needed
