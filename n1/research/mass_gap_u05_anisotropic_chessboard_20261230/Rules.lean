import StripBound.Stack
import StripBound.Costs

/-! The two geometric identities needed on the torus. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
structure Width (h d ℓ : ℝ) (H : ℕ) : Prop where
  pos : 0 < ℓ
  steps : 1 ≤ H
  grid : ∃ m : ℕ, ℓ = 2 * m * h
  side : d = 2 * H * ℓ

structure Rules (A : Finset Label) (h d : ℝ) (θ : Fin 4 → Label → Label)
    (L : Word → ℝ) : Prop where
  pos : ∀ w, 0 ≤ L w
  empty : L [] ≤ 1
  closed : ∀ μ, ∀ V ∈ A, θ μ V ∈ A
  twice : ∀ μ, ∀ V ∈ A, θ μ (θ μ V) = V
  turn : ∀ {δ}, 0 < δ → ∀ μ k (u v : Word), Safe A d δ (u ++ v) →
    Safe A d δ (slide μ (h*(k:ℤ)) v ++ slide μ (h*k+d) u) →
    L (u ++ v) = L (slide μ (h*k) v ++ slide μ (h*k+d) u)
  fold : ∀ {δ}, 0 < δ → ∀ μ (u v : Word),
    Slab A d δ μ (-(d/2)) 0 u → Slab A d δ μ 0 (d/2) v →
    L (u ++ v) ^ 2 ≤ L (u ++ reflW θ μ u) * L (reflW θ μ v ++ v)

theorem Width.step (p : Width h d ℓ H) : ∃ k : ℤ, ℓ/2 = h*k := by
  obtain ⟨m,r⟩ := p.grid
  exact ⟨m,by rw [r];push_cast;ring⟩

theorem Width.fits (p : Width h d ℓ H) : ℓ ≤ d/2 := by
  have z : (1:ℝ) ≤ H := by exact_mod_cast p.steps
  rw [p.side]
  nlinarith [p.pos]

theorem Width.moves (p : Width h d ℓ H) (k : ℕ) : ∃ q : ℤ, h*q = -(k*ℓ) := by
  obtain ⟨m,r⟩ := p.grid
  exact ⟨- 2 * m * k,by rw [r];push_cast;ring⟩

theorem Rules.translate (p : Rules A h d θ L) (hd : 0 < δ)
    (k : ℤ) (hw : Safe A d δ w) (hw' : Safe A d δ (slide μ (h*k) w)) :
    L w = L (slide μ (h*k) w) := by
  have r : slide μ (h*k+d) [] = [] := rfl
  simpa only [r,List.nil_append,List.append_nil] using
    p.turn hd μ k [] w hw (by simpa only [r,List.append_nil] using hw')

def stack (μ : Fin 4) (ℓ d : ℝ) (f : α → Word) (x : List α) : Word :=
  place μ ℓ f (-(d/2)) x

theorem stack_safe (r : Width h d ℓ H) (hd : 0 ≤ δ)
    (s : ∀ j, Slab A d δ μ 0 ℓ (f j)) (hx : x.length = 2*H) :
    Safe A d δ (stack μ ℓ d f x) := by
  apply (place_slab (x := x) (fun j _ => s j) r.pos.le hd (-(d/2))).safe le_rfl
  rw [hx,r.side]
  push_cast
  linarith

#print axioms StripBound.Width
#print axioms StripBound.Rules
#print axioms StripBound.Width.step
#print axioms StripBound.Width.fits
#print axioms StripBound.Width.moves
#print axioms StripBound.Rules.translate
#print axioms StripBound.stack
#print axioms StripBound.stack_safe

end StripBound
end
