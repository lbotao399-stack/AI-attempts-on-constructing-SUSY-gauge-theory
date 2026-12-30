import MassLift.Spin

/-! Constants testing the two distinct spin indices at one fixed color. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff

def selectSpin (p : SpinPair) : Fin 2 → Fin 4 := ![p.val.1,p.val.2]

def twoSpins (p : SpinPair) : Smooth where
  A _ _ _ := 0
  A_smooth _ := contDiff_const
  size := 2
  ψ k α _ a := if a = 0 ∧ α = selectSpin p k then 1 else 0
  ψ_smooth _ _ := contDiff_const

theorem constant_free (p : SpinPair) : (twoSpins p).Free where
  radial x a := by simp [twoSpins]
  maxwell ν x := by simp [twoSpins,partialD]
  dirac k α x := by simp [twoSpins,partialD]

theorem chosen_factor (p : SpinPair) (i : Fin 2) (a : Fin 3) :
    (twoSpins p).factor (.gluino [] (selectSpin p i),a) =
      if a = 0 then ExteriorAlgebra.ι ℂ (Pi.single i 1 : Fin 2 → ℂ) else 0 := by
  have ne := p.property.ne
  split_ifs with ha
  · refine congrArg (ExteriorAlgebra.ι ℂ) (funext fun k : Fin 2 => ?_)
    change (if a = 0 ∧ selectSpin p i = selectSpin p k then (1 : ℂ) else 0) = _
    fin_cases i <;> fin_cases k <;> simp [ha,selectSpin,ne,Ne.symm ne]
  · refine (congrArg (ExteriorAlgebra.ι ℂ) (funext fun k : Fin 2 => ?_)).trans (map_zero _)
    simp [Smooth.covs,twoSpins,ha]

theorem other_factor (p : SpinPair) (α : Fin 4)
    (ha : α ≠ p.val.1) (hb : α ≠ p.val.2) (a : Fin 3) :
    (twoSpins p).factor (.gluino [] α,a) = 0 := by
  refine (congrArg (ExteriorAlgebra.ι ℂ) (funext fun k : Fin 2 => ?_)).trans (map_zero _)
  change (if a = 0 ∧ α = selectSpin p k then (1 : ℂ) else 0) = _
  fin_cases k <;> simp [selectSpin,ha,hb]

def spinRead (p : SpinPair) : Third →ₗ[ℂ] Smooth.Grassmann 2 :=
  (twoSpins p).eval ∘ₗ view

theorem spin_read (p q : SpinPair) :
    spinRead p (pairLabel q) = ∑ a : Fin 3,
      (twoSpins p).factor (.gluino [] q.val.1,a) * (twoSpins p).factor (.gluino [] q.val.2,a) := by
  have h : spinRead p (pairLabel q) = (twoSpins p).value (singletRaw q.val.1 q.val.2) :=
    by
      change (twoSpins p).eval (classicalZero.mkQ (singletRaw q.val.1 q.val.2)) = _
      rw [Smooth.eval, Submodule.mkQ_apply, Submodule.liftQ_apply]
      rfl
  simp only [h,singletRaw,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_sum,map_mul,Smooth.value,FreeAlgebra.lift_ι_apply]

theorem spin_live (p : SpinPair) : spinRead p (pairLabel p) ≠ 0 := by
  have a : selectSpin p 0 = p.val.1 := rfl
  have b : selectSpin p 1 = p.val.2 := rfl
  rw [spin_read]
  simp only [← a,← b,chosen_factor]
  rw [Finset.sum_eq_single 0]
  · simpa using two_forms
  · intro c _ hc
    simp [hc]
  · simp

theorem spin_off (p q : SpinPair) (h : q ≠ p) : spinRead p (pairLabel q) = 0 := by
  have e : q.val.1 ≠ p.val.1 ∧ q.val.1 ≠ p.val.2 ∨
      q.val.2 ≠ p.val.1 ∧ q.val.2 ≠ p.val.2 := by
    have a := q.property
    have b := p.property
    have c : q.val.1 ≠ p.val.1 ∨ q.val.2 ≠ p.val.2 := by
      by_contra! d
      exact h (Subtype.ext (Prod.ext d.1 d.2))
    omega
  rw [spin_read]
  apply Finset.sum_eq_zero
  intro a _
  rcases e with e|e
  · rw [other_factor p _ e.1 e.2,zero_mul]
  · rw [other_factor p _ e.1 e.2,mul_zero]

#print axioms MassLift.selectSpin
#print axioms MassLift.twoSpins
#print axioms MassLift.constant_free
#print axioms MassLift.chosen_factor
#print axioms MassLift.other_factor
#print axioms MassLift.spinRead
#print axioms MassLift.spin_read
#print axioms MassLift.spin_live
#print axioms MassLift.spin_off

end MassLift
end
