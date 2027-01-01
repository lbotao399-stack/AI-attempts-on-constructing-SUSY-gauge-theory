import TargetBareClover.Selective

/-! Injectivity of the fine coordinate reduction on the needed window, uniformly in the coarse site. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

variable {n : ℕ+}

def window (y : Point) : Prop := ∀ k, -1 ≤ y k ∧ y k ≤ 2

theorem first_step (i : Fin 4) (s : Bool) (k : Fin 4) :
    -1 ≤ displacement i s k ∧ displacement i s k ≤ 1 := by
  cases s <;> by_cases e : k = i <;> simp [displacement,e]

theorem window_at (i : Fin 4) (s : Bool) : window (1 + displacement i s) := by
  intro k
  have := first_step i s k
  rw [Pi.add_apply,Pi.one_apply]
  omega

theorem window_back (i j : Fin 4) (s : Bool) :
    window (1 + displacement i s - Pi.single j 1) := by
  intro k
  have := first_step i s k
  rw [Pi.sub_apply,Pi.add_apply,Pi.one_apply]
  by_cases h : k = j
  · rw [h,Pi.single_eq_same]
    subst k
    omega
  · rw [Pi.single_eq_of_ne h]
    omega

theorem window_injective (hn : 2 ≤ n.val) (x : Lattice n) {y z : Point}
    (hy : window y) (hz : window z) :
    seenPoint x y = seenPoint x z ↔ y = z := by
  refine ⟨fun h => ?_,congrArg _⟩
  funext i
  have r := congrFun h i
  unfold seenPoint at r
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,PNat.mul_coe,PNat.val_ofNat] at r
  have a := hy i
  have b := hz i
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs r (by omega)
  omega

def finePulse (x : Lattice n) (i j : Fin 4) (g : SU2) : GaugeField (n*2) :=
  fun e => if e = (fineSite x + unitStep i,j) then g else 1

theorem pulse_on (hn : 2 ≤ n.val) (x : Lattice n) (i j : Fin 4) (g : SU2)
    {y : Point} (h : window y) (k : Fin 4) :
    seenLinks x (finePulse x i j g) (y,k) = pulse i j g (y,k) := by
  change finePulse x i j g (seenPoint x y,k) = _
  simp only [finePulse,← seen_next,Prod.mk.injEq,
    window_injective hn x h (window_at _ _),pulse,outer]
  rfl

end
end TargetBareClover

#print axioms TargetBareClover.window
#print axioms TargetBareClover.first_step
#print axioms TargetBareClover.window_at
#print axioms TargetBareClover.window_back
#print axioms TargetBareClover.window_injective
#print axioms TargetBareClover.finePulse
#print axioms TargetBareClover.pulse_on
