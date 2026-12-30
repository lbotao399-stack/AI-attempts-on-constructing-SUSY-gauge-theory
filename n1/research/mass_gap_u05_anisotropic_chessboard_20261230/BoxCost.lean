import StripBound.Eliminate

/-! The time width and the three spatial widths are chosen independently. -/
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
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
variable {s : ℝ} {G : ℕ} {A' : Finset Label}
theorem temporal_copies (p : Rules A h d θ L) (q : Width h d ℓ H)
    (y : Width h d s G) (hd : 0 < δ) (hx : 0 < X)
    (g : Charge A L d δ r B C X) (hw : Slab A d δ 0 0 ℓ w)
    (b : BoundedTests r B w) (e : InAxes transverseAxes s δ w) :
    Copies θ 0 ℓ d H L w (Real.exp (C*ℓ*s^3) * X ^ w.length) := by
  intro z hz
  let f := orient θ 0 ℓ w
  have su := stack_safe q hd.le (f := f) (fun j => hw.orient p j) hz
  have bu : BoundedTests r B (stack 0 ℓ d f z) :=
    BoundedTests.place (fun j _ => b.orient θ 0 ℓ j) 0 ℓ _
  have eu : InAxes transverseAxes s δ (stack 0 ℓ d f z) := by
    intro ν hn
    have ne : ν ≠ 0 := by
      intro eq
      subst ν
      exact (by decide : (0 : Fin 4) ∉ transverseAxes) hn
    exact place_other (fun j _ => (e ν hn).orient ne θ ℓ j) ne _ _
  have he := column p y hd hx g su bu eu
  have len : (stack 0 ℓ d f z).length = w.length*(2*H) := by
    rw [stack,placed_length (k := w.length) (fun j _ => orient_length _ _ _ _ _),hz]
  rw [len] at he
  rw [mul_pow,← Real.exp_nat_mul,← pow_mul]
  rw [show ((2*H:ℕ):ℝ)*(C*ℓ*s^3) = C*d*s^3 by rw [q.side]; push_cast;ring]
  exact he

theorem Slab.weaken {ε : ℝ} (g : Slab A d δ μ a b w) (e : ε ≤ δ) (i : A ⊆ A') :
    Slab A' d ε μ a b w where
  labels p hp := i (g.labels p hp)
  sep := g.sep.imp fun {_ _} h x hx y hy => e.trans (h x hx y hy)
  own := g.own.widen (by linarith) (by linarith)
  transverse ν hn := (g.transverse ν hn).widen (by linarith) (by linarith)

theorem Copies.increase {Y : ℝ} (p : Copies θ μ ℓ d H L w X)
    (hx : 0 ≤ X) (e : X ≤ Y) : Copies θ μ ℓ d H L w Y :=
  fun x h => (p x h).trans (pow_le_pow_left₀ hx e _)

theorem Rules.restrict (p : Rules A h d θ L) (sub : A' ⊆ A)
    (mem : ∀ μ, ∀ V ∈ A', θ μ V ∈ A') : Rules A' h d θ L where
  pos := p.pos
  empty := p.empty
  closed := mem
  twice μ V hv := p.twice μ V (sub hv)
  turn hd μ k u v a b := p.turn hd μ k u v
    ⟨fun _ ht => sub (a.labels _ ht),a.sep,a.inside⟩
    ⟨fun _ ht => sub (b.labels _ ht),b.sep,b.inside⟩
  fold hd μ u v a b := p.fold hd μ u v (a.weaken le_rfl sub) (b.weaken le_rfl sub)

#print axioms StripBound.temporal_copies
#print axioms StripBound.Slab.weaken
#print axioms StripBound.Copies.increase
#print axioms StripBound.Rules.restrict

end StripBound
end
