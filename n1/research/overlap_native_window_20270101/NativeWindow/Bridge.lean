import NativeWindow.Alphabets

/-! At each fixed dimension first, allow a different period onset. No onset dependence on word length, test distance or accuracy is introduced. -/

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
variable {G : Set Label} {z z' : NativeDelay.Scalar}

abbrev Orders := ℕ → Finset Label → ℕ → ℕ

def BridgeAt (G : Set Label) (R : Renormalization tr) (z : NativeDelay.Scalar)
    (R' : Renormalization tr) (z' : NativeDelay.Scalar)
    (r : Orders) (d i : ℕ) :=
  ∀ (A : Finset Label) (n : ℕ) (δ M η : ℝ), bounded d A → (∀ V ∈ A, V ∈ G) →
    0 < δ → 0 < η → ∀ᶠ N in atTop, ∀ w, Plain tr i A n (r d A n) δ M w →
      ‖wordVal R z i N w - wordO R' z' i N w‖ ≤ η

def maxOrder (r : Orders) (A : Finset Label) (n : ℕ) :=
  orderCap (fun j S => r j S n) A

theorem lower {r : Orders} (p : ∀ j v, v ∈ G → window j v ∈ G)
    (a : ∀ᶠ i in atTop, ∀ j ≤ m i, BridgeAt G R z R' z' r j i) :
    ∀ᶠ i in atTop, ∀ (A : Finset Label) (n : ℕ) (δ M η : ℝ), (∀ V ∈ A, V ∈ G) →
    0 < δ → 0 < η → ∀ᶠ N in atTop, ∀ w, Plain tr i A n (maxOrder r A n) δ M w →
      ‖wordVal (truncate R m) (scalar m z) i N w -
        wordO (truncate R' m) (scalar m z') i N w‖ ≤ η := by
  filter_upwards [a] with i b
  intro S n δ M η g t u
  let j := min (m i) (height S)
  have y : ∀ v ∈ imageAt S j, v ∈ G := by
    intro v e
    obtain ⟨w,h,rfl⟩ := mem_imageAt.mp e
    exact p j w (g _ h)
  filter_upwards [b j (min_le_left _ _) _ n δ M η (image_small S j) y t u] with N f
  intro w q
  rw [cut_plain,cut_ordered]
  exact f _ (plain_cut (r := fun d A => r d A n) q (m i))

theorem lowerN {r : Orders} (p : ∀ j v, v ∈ G → window j v ∈ G)
    (a : ∀ᶠ i in atTop, ∀ j ≤ m i, BridgeAt G R z R' z' r j i) :
    ContactIsLowerN G (truncate R m) (scalar m z) (truncate R' m) (scalar m z') :=
  ⟨maxOrder r,lower p a⟩

theorem lowerAll {r : ℕ → Finset Label → ℕ} (p : ∀ j v, v ∈ G → window j v ∈ G)
    (a : ∀ᶠ i in atTop, ∀ j ≤ m i,
      BridgeAt G R z R' z' (fun d A _ => r d A) j i) :
    ContactIsLower G (truncate R m) (scalar m z) (truncate R' m) (scalar m z') :=
  ⟨orderCap r,lower p a⟩

end NativeWindow

#print axioms NativeWindow.lower
#print axioms NativeWindow.lowerN
#print axioms NativeWindow.lowerAll
