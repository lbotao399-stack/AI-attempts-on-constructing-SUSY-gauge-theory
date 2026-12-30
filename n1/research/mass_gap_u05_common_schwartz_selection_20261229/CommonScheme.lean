import XuGap.CommonFamily
import XuGap.CommonSpan

/-!
# Quantifiers of the two compactness statements

Period precedes cutoff in the array. The cutoff is sent to infinity
first. A single strictly increasing map of cutoff indices must work
across every period, arity, label tuple and ordered test.
-/

noncomputable section
open Filter Topology Function
namespace XuGap.CommonOS

abbrev ArrayOf (L : Type) := ℕ → ℕ → ∀ k, (Fin k → L) → Tests k → ℂ

variable {L : Type} [AddCommGroup L] [Module ℂ L] (X : ArrayOf L)

structure Separate : Prop where
  labels : ∀ i N k f, LinearSlots (fun V => X i N k V f)
  tests : ∀ i N k V (f : Tests k) j g,
    X i N k V f - X i N k V (update f j g) = X i N k V (update f j (f j-g))

def box (c : ℕ → ℕ) (i k : ℕ) (V : Fin k → L) (f : Tests k) :=
  limUnder atTop (fun N => X i (c N) k V f)

def AtCell (c : ℕ → ℕ) (i k : ℕ) (V : Fin k → L) (p : Cell k) : Prop :=
  ∀ f, Fits (slab p) f → Tendsto (fun N => X i (c N) k V f) atTop (𝓝 (box X c i k V f))

def Inner (c : ℕ → ℕ) : Prop :=
  ∀ i k V f, Ordered f → Tendsto (fun N => X i (c N) k V f) atTop (𝓝 (box X c i k V f))

def FirstBounds : Prop :=
  ∀ i k V (p : Cell k), Control (slab p) (fun N => X i N k V)

def SecondBounds (c : ℕ → ℕ) : Prop :=
  ∀ k V (p : Cell k), Control (slab p) (fun i => box X c i k V)

def DoubleBounds : Prop :=
  ∀ k V (p : Cell k), ∃ (C : ℝ) (s : Orders), ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∀ f, Fits (slab p) f → ‖X i N k V f‖ ≤ C * ∏ j, size s (f j)

def Both (p c : ℕ → ℕ) : Prop :=
  ∀ k V f, Ordered f → Iterates (fun i N => X (p i) (c N) k V f)

variable {X}

theorem Separate.first (h : Separate X) (i : ℕ) (c : ℕ → ℕ) (k : ℕ) (f : Tests k) :
    LinearSlots (fun V N => X i (c N) k V f) :=
  ⟨fun _ _ _ _ => funext fun N => (h.labels i (c N) k f).add _ _ _ _,
   fun _ _ _ _ => funext fun N => (h.labels i (c N) k f).scale _ _ _ _⟩

theorem Separate.both (h : Separate X) (p c : ℕ → ℕ) (k : ℕ) (f : Tests k) :
    LinearSlots (fun V i N => X (p i) (c N) k V f) :=
  ⟨fun _ _ _ _ => funext fun i => (h.first (p i) c k f).add _ _ _ _,
   fun _ _ _ _ => funext fun i => (h.first (p i) c k f).scale _ _ _ _⟩

theorem AtCell.sub (h : Separate X) {c : ℕ → ℕ} {i k : ℕ} {V : Fin k → L}
    {p : Cell k} (e : AtCell X c i k V p) :
    SubSlot (slab p) (box X c i k V) :=
  subslot_limit (X := fun N => X i (c N) k V) e
    (Eventually.of_forall fun N f _ j g _ => h.tests i (c N) k V f j g)

#print axioms XuGap.CommonOS.ArrayOf
#print axioms XuGap.CommonOS.Separate
#print axioms XuGap.CommonOS.box
#print axioms XuGap.CommonOS.AtCell
#print axioms XuGap.CommonOS.Inner
#print axioms XuGap.CommonOS.FirstBounds
#print axioms XuGap.CommonOS.SecondBounds
#print axioms XuGap.CommonOS.DoubleBounds
#print axioms XuGap.CommonOS.Both
#print axioms XuGap.CommonOS.Separate.first
#print axioms XuGap.CommonOS.Separate.both
#print axioms XuGap.CommonOS.AtCell.sub

end XuGap.CommonOS
