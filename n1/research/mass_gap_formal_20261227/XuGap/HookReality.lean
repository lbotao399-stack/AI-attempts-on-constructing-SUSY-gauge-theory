import XuGap.HookFields

/-!
# Reality of the actual components

Use the formal adjoint on fields. Real translation derivatives
commute with it. No assumption is made on spectral projections
of unbounded operators.
-/
noncomputable section
namespace XuGap
variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    {d : Fin 4 → Module.End ℂ X} {T : Fin 4 → Fin 4 → X} {J : Fin 4 → X}

set_option maxHeartbeats 1500000 in
theorem rawHook_real (f : X →ₗ⋆[ℂ] X)
    (hd : ∀ i x, f (d i x) = d i (f x))
    (hT : ∀ i j, f (T i j) = T i j) (hJ : ∀ i, f (J i) = J i) (κ : ℝ) :
    (rawHook d T J κ).map f = rawHook d T J κ := by
  simp [rawHook,hookMix,hookBlend,stressPair,axialPair,exteriorPair,hookPanelFrom,
    HookSix.map,HookPanel.map,HookPanel.row1,HookPanel.row2,HookPanel.row3,
    map_smulₛₗ,map_ofNat,hd,hT,hJ]

theorem realHook_component (f : X →ₗ⋆[ℂ] X)
    (hd : ∀ i x, f (d i x) = d i (f x))
    (hT : ∀ i j, f (T i j) = T i j) (hJ : ∀ i, f (J i) = J i) (κ : ℝ)
    (i j k : Fin 4) :
    f ((realHook d T J κ).tensor i j k) = (realHook d T J κ).tensor i j k := by
  have h : (realHook d T J κ).map f = realHook d T J κ := by
    rw [realHook,← HookSix.real,rawHook_real f hd hT hJ]
  refine Eq.trans ?_ (congrArg (fun A => A.tensor i j k) h)
  let A := realHook d T J κ
  change f (A.tensor i j k) = (A.map f).tensor i j k
  have h₁ (P : HookPanel X) :
      (P.map f).row1 k = f (P.row1 k) ∧ (P.map f).row2 k = f (P.row2 k) ∧
        (P.map f).row3 k = f (P.row3 k) := by
    fin_cases k <;> simp [HookPanel.map,HookPanel.row1,HookPanel.row2,HookPanel.row3]
  fin_cases i <;> fin_cases j <;>
    simp [HookSix.tensor,HookSix.map,(h₁ A.e).1,(h₁ A.e).2.1,(h₁ A.e).2.2,
      (h₁ A.b).1,(h₁ A.b).2.1,(h₁ A.b).2.2]

#print axioms XuGap.rawHook_real
#print axioms XuGap.realHook_component
end XuGap
