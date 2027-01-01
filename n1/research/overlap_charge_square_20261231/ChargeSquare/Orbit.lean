import LatticeDag.Charges

/-! Local nilpotence under a derivation acting on vectors and on insertions. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Killed (Z : Module.End ℂ V) (v : V) : Prop := ∃ n : ℕ, (Z ^ n) v = 0

variable {A : Module.End ℂ V} {D : Module.End ℂ W}

theorem more {v : V} {n : ℕ} (h : (A^n) v = 0) (m : ℕ) : (A^(m+n)) v = 0 := by
  rw [pow_add, Module.End.mul_apply, h, map_zero]

theorem sum_killed {v w : V} (hv : Killed A v) (hw : Killed A w) : Killed A (v + w) := by
  obtain ⟨m,hm⟩ := hv
  obtain ⟨n,hn⟩ := hw
  exact ⟨m+n, by rw [map_add, more hn m, add_zero, add_comm m n, more hm n]⟩

theorem back {v : V} (h : Killed A (A v)) : Killed A v := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, by rw [pow_succ, Module.End.mul_apply, hk]⟩

theorem insert (F : W →ₗ[ℂ] Module.End ℂ V)
    (move : ∀ w, A * F w = F w * A + F (D w))
    {w : W} (hw : Killed D w) {v : V} (hv : Killed A v) : Killed A (F w v) := by
  obtain ⟨n,hn⟩ := hw
  induction n generalizing w v with
  | zero =>
    change w = 0 at hn
    exact ⟨0, by simp [hn]⟩
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    obtain ⟨m,hm⟩ := hv
    induction m generalizing v with
    | zero =>
      change v = 0 at hm
      exact ⟨0, by simp [hm]⟩
    | succ m im =>
      apply back
      rw [← Module.End.mul_apply, move, LinearMap.add_apply, Module.End.mul_apply]
      exact sum_killed (im (by rw [← Module.End.mul_apply, ← pow_succ]; exact hm))
        (ih ⟨_,hm⟩ hn)

end ChargeSquare

#print axioms ChargeSquare.more
#print axioms ChargeSquare.sum_killed
#print axioms ChargeSquare.back
#print axioms ChargeSquare.insert
