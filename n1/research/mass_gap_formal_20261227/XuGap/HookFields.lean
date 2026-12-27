import XuGap.PauliWedge

/-!
# The two derivative tensors in Appendix D.1

The stress term enters with antisymmetrization factor 1/2. The axial
term is already antisymmetric. Only the latter sees the Lorentz star.
-/
noncomputable section
namespace XuGap
variable {X : Type*} [AddCommGroup X] [Module ℂ X]

def hookBlend (T F : HookPanel X) (c : ℂ) : HookPanel X :=
  hookPanelFrom ((1/2:ℂ) • T.row1 + c • F.row1)
    ((1/2:ℂ) • T.row2 + c • F.row2) ((1/2:ℂ) • T.row3 + c • F.row3)

def hookMix (T F : HookSix X) (c : ℂ) : HookSix X :=
  ⟨hookBlend T.e F.b c,hookBlend T.b F.e (-c)⟩

theorem hook_blend (T F : HookPanel X) (c : ℂ) (k : Fin 4) :
    (hookBlend T F c).row1 k = (1/2:ℂ) • T.row1 k + c • F.row1 k ∧
    (hookBlend T F c).row2 k = (1/2:ℂ) • T.row2 k + c • F.row2 k ∧
    (hookBlend T F c).row3 k = (1/2:ℂ) • T.row3 k + c • F.row3 k := by
  fin_cases k <;> exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem hook_mix_pair (T F : HookSix X) (c : ℂ) {ζ : ℂ} (hz : ζ^2 = -1) (a b : ℂ)
    (k : Fin 4) : (hookMix T F c).pair ζ a b k =
      (1/2:ℂ) • T.pair ζ a b k + (c*ζ) • F.pair ζ a b k := by
  obtain ⟨h1,h2,h3⟩ := hook_blend T.e F.b c k
  obtain ⟨h4,h5,h6⟩ := hook_blend T.b F.e (-c) k
  simp only [HookSix.pair,hookMix,h1,h2,h3,h4,h5,h6]
  match_scalars <;> ring_nf <;> simp only [hz] <;> ring

theorem hook_mix_spin (T F : HookSix X) (c : ℂ) {ζ : ℂ} (hz : ζ^2 = -1) (a b : ℂ)
    (j : Fin 2) : (hookMix T F c).spin ζ a b j =
      (1/2:ℂ) • T.spin ζ a b j + (c*ζ) • F.spin ζ a b j := by
  have e : (hookMix T F c).pair ζ a b =
      (1/2:ℂ) • T.pair ζ a b + (c*ζ) • F.pair ζ a b :=
    funext (hook_mix_pair T F c hz a b)
  rw [HookSix.spin,e,map_add,map_smul,map_smul]
  rfl

variable (d : Fin 4 → Module.End ℂ X) (T : Fin 4 → Fin 4 → X) (J : Fin 4 → X)

def stressPair : HookSix X := exteriorPair (fun i j k => d i (T j k))
def axialPair : HookSix X := exteriorPair (fun i j k => d k (d i (J j)))

def rawHook (κ : ℝ) : HookSix X :=
  hookMix (stressPair d T) (axialPair d J) (-3/(4*(κ:ℂ)))

def realHook (κ : ℝ) : HookSix X := (rawHook d T J κ).project

def stressSlot (ζ a b : ℂ) (i j : Fin 2) :=
  pauliLast ζ a b i (fun k => pauliLast ζ a b j (T k))

def spinD (ζ a b : ℂ) (i : Fin 2) := pauliLast ζ a b i d
def spinJ (ζ a b : ℂ) (i : Fin 2) := pauliLast ζ a b i J

set_option maxHeartbeats 900000 in
theorem stress_pair_spin (ζ a b : ℂ) (j : Fin 2) :
    (stressPair d T).spin ζ a b j =
      spinD d ζ a b 0 (stressSlot T ζ a b 1 j) -
      spinD d ζ a b 1 (stressSlot T ζ a b 0 j) := by
  have e : (stressPair d T).pair ζ a b = fun k =>
      pauliCross ζ a b (fun i l => d i (T l k)) :=
    funext (exterior_pair ζ a b _)
  have f := pauli_twist ζ a b (fun i l k => d i (T l k)) (pauliLast ζ a b j)
  rw [HookSix.spin,e]
  change pauliLast ζ a b j (pauliCross ζ a b (fun i l k => d i (T l k))) = _
  rw [← f]
  simp only [pauli_natural ζ a b j _ (d _)]
  change pauli0 ζ a b (fun i => pauli1 ζ a b (fun l => d i (pauliLast ζ a b j (T l)))) -
    pauli1 ζ a b (fun i => pauli0 ζ a b (fun l => d i (pauliLast ζ a b j (T l)))) = _
  simp [spinD,stressSlot,pauliLast,pauli0,pauli1,LinearMap.sub_apply]

theorem axial_pair_spin (ζ a b : ℂ) (j : Fin 2) :
    (axialPair d J).spin ζ a b j = spinD d ζ a b j
      (spinD d ζ a b 0 (spinJ J ζ a b 1) - spinD d ζ a b 1 (spinJ J ζ a b 0)) := by
  have e : (axialPair d J).pair ζ a b = fun k =>
      d k (pauliCross ζ a b (fun i l => d i (J l))) := by
    funext k
    rw [axialPair,exterior_pair,pauli_twist]
  rw [HookSix.spin,e]
  have hc : pauliCross ζ a b (fun i l => d i (J l)) =
      spinD d ζ a b 0 (spinJ J ζ a b 1) - spinD d ζ a b 1 (spinJ J ζ a b 0) := by
    simp [spinD,spinJ,pauliLast,pauliCross,pauli0,pauli1,LinearMap.sub_apply]
  rw [hc]
  fin_cases j <;> simp [spinD,pauliLast,pauli0,pauli1,LinearMap.sub_apply]

#print axioms XuGap.hook_blend
#print axioms XuGap.hook_mix_pair
#print axioms XuGap.hook_mix_spin
#print axioms XuGap.stress_pair_spin
#print axioms XuGap.axial_pair_spin
end XuGap
