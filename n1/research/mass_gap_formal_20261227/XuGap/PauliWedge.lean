import XuGap.HookReal

/-!
# Pauli rows, contraction and Lorentz duality

The symbol used here is σ = (1,σ₁,σ₂,σ₃) for ζ = i. The conjugate
symbol is obtained by ζ = −i. No conjugation is applied to the field
entries. The last index has the same σ as the first two.
-/
noncomputable section
namespace XuGap

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def pauli0 (ζ a b : ℂ) (v : Fin 4 → X) :=
  a • v 0 + b • v 1 - (ζ*b) • v 2 + a • v 3

def pauli1 (ζ a b : ℂ) (v : Fin 4 → X) :=
  b • v 0 + a • v 1 + (ζ*a) • v 2 - b • v 3

def pauliLast (ζ a b : ℂ) (j : Fin 2) : (Fin 4 → X) →ₗ[ℂ] X where
  toFun := if j = 0 then pauli0 ζ a b else pauli1 ζ a b
  map_add' := by
    intro u v
    split <;> simp only [pauli0,pauli1,Pi.add_apply] <;> module
  map_smul' := by
    intro c v
    split <;> simp only [pauli0,pauli1,Pi.smul_apply,RingHom.id_apply] <;> module

theorem pauli_natural (ζ a b : ℂ) (j : Fin 2) (v : Fin 4 → X) (f : X →ₗ[ℂ] Y) :
    pauliLast ζ a b j (fun i => f (v i)) = f (pauliLast ζ a b j v) := by
  fin_cases j <;> simp [pauliLast,pauli0,pauli1]

def pauliCross (ζ a b : ℂ) (v : Fin 4 → Fin 4 → X) :=
  pauli0 ζ a b (fun i => pauli1 ζ a b (v i)) - pauli1 ζ a b (fun i => pauli0 ζ a b (v i))

set_option maxHeartbeats 850000 in
theorem pauli_wedge (ζ a b : ℂ) (v : Fin 4 → Fin 4 → X) :
    pauliCross ζ a b v =
      (a^2-b^2) • ((v 0 1-v 1 0) - ζ • (v 2 3-v 3 2)) +
      (a^2+b^2) • (ζ • (v 0 2-v 2 0) + (v 3 1-v 1 3)) -
      (2*a*b) • ((v 0 3-v 3 0) - ζ • (v 1 2-v 2 1)) := by
  unfold pauliCross pauli0 pauli1
  module

theorem pauli_twist (ζ a b : ℂ) (v : Fin 4 → Fin 4 → X) (f : X →ₗ[ℂ] Y) :
    pauliCross ζ a b (fun i j => f (v i j)) = f (pauliCross ζ a b v) := by
  simp [pauliCross,pauli0,pauli1]

def HookSix.pair (A : HookSix X) (ζ a b : ℂ) (k : Fin 4) :=
  (a^2-b^2) • (A.e.row1 k - ζ • A.b.row1 k) +
  (a^2+b^2) • (ζ • A.e.row2 k + A.b.row2 k) -
  (2*a*b) • (A.e.row3 k - ζ • A.b.row3 k)

def HookSix.spin (A : HookSix X) (ζ a b : ℂ) (j : Fin 2) :=
  pauliLast ζ a b j (A.pair ζ a b)

set_option maxHeartbeats 2500000 in
theorem HookSix.spin_samples (A : HookSix X) {ζ : ℂ} (hz : ζ^2 = -1) (a b : ℂ) :
    A.spin ζ a b 0 = (A.chiral ζ).left a b ∧ A.spin ζ a b 1 = (A.chiral ζ).right a b := by
  constructor
  · change pauli0 ζ a b (A.pair ζ a b) = _
    simp [pauli0,pair,chiral,HookPanel.left,HookPanel.sample,HookPanel.row1,
      HookPanel.row2,HookPanel.row3]
    match_scalars <;> ring_nf <;> simp only [hz] <;> ring
  · change pauli1 ζ a b (A.pair ζ a b) = _
    simp [pauli1,pair,chiral,HookPanel.right,HookPanel.sample,HookPanel.row1,
      HookPanel.row2,HookPanel.row3]
    match_scalars <;> ring_nf <;> simp only [hz] <;> ring

def hookPanelFrom (v : Fin 4 → X) (w : Fin 4 → X) (u : Fin 4 → X) : HookPanel X :=
  ⟨v 0,v 1,v 2,v 3,w 0,w 1,w 2,w 3,u 0,u 1,u 2,u 3⟩

def exteriorPair (v : Fin 4 → Fin 4 → Fin 4 → X) : HookSix X :=
  ⟨hookPanelFrom (v 0 1-v 1 0) (v 0 2-v 2 0) (v 0 3-v 3 0),
    hookPanelFrom (v 2 3-v 3 2) (v 3 1-v 1 3) (v 1 2-v 2 1)⟩

theorem exterior_pair (ζ a b : ℂ) (v : Fin 4 → Fin 4 → Fin 4 → X) (k : Fin 4) :
    (exteriorPair v).pair ζ a b k = pauliCross ζ a b (fun i j => v i j k) := by
  rw [pauli_wedge]
  fin_cases k <;> rfl

#print axioms XuGap.pauli_natural
#print axioms XuGap.pauli_wedge
#print axioms XuGap.pauli_twist
#print axioms XuGap.HookSix.spin_samples
#print axioms XuGap.exterior_pair
end XuGap
