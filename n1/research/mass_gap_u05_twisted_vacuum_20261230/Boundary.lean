import TwistedVacuum.Positive

/-! The two parity channels of a reflected cut. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {Z : Type} {K : Z → Z → ℝ} {τ : Z → Z} {ε : ℝ}


structure Reflection (K : Z → Z → ℝ) (τ : Z → Z) : Prop where
  symm : ∀ x y, K x y = K y x
  positive : ∀ {ι : Type} [Fintype ι] (x : ι → Z), Positive fun i j => K (x i) (x j)
  isometry : ∀ x y, K (τ x) (τ y) = K x y
  adjoint : ∀ x y, K (τ x) y = K x (τ y)

def channel (K : Z → Z → ℝ) (τ : Z → Z) (ε : ℝ) (x y : Z) : ℝ :=
  K x y + ε * K x (τ y)

theorem Reflection.symm_exit (h : Reflection K τ) (x y : Z) : K x (τ y) = K y (τ x) := by
  rw [h.symm, h.adjoint]

theorem Reflection.symm_channel (h : Reflection K τ) (x y : Z) :
    channel K τ ε x y = channel K τ ε y x := by
  unfold channel
  rw [h.symm x y, h.symm_exit x y]

theorem Reflection.double {ι : Type} [Fintype ι] (h : Reflection K τ)
    (he : ε * ε = 1) (x : ι → Z) (c : ι → ℝ) :
    let z (i : ι × Bool) := if i.2 then τ (x i.1) else x i.1
    let b (i : ι × Bool) := if i.2 then ε * c i.1 else c i.1
    form (fun i j => K (z i) (z j)) b = 2 * form (fun i j => channel K τ ε (x i) (x j)) c := by
  dsimp only
  simp only [form, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold channel
  rw [h.isometry, h.adjoint]
  linear_combination (c i * c j * K (x i) (x j)) * he

theorem Reflection.positive_channel {ι : Type} [Fintype ι] (h : Reflection K τ)
    (he : ε * ε = 1) (x : ι → Z) : Positive (fun i j => channel K τ ε (x i) (x j)) := by
  intro c
  let z (i : ι × Bool) := if i.2 then τ (x i.1) else x i.1
  let b (i : ι × Bool) := if i.2 then ε * c i.1 else c i.1
  have hn := h.positive z b
  have h' : 0 ≤ 2 * form (fun i j => channel K τ ε (x i) (x j)) c :=
    (h.double he x c) ▸ hn
  exact nonneg_of_mul_nonneg_right h' (by norm_num)

#print axioms TwistedVacuum.Reflection
#print axioms TwistedVacuum.channel
#print axioms TwistedVacuum.Reflection.symm_exit
#print axioms TwistedVacuum.Reflection.symm_channel
#print axioms TwistedVacuum.Reflection.double
#print axioms TwistedVacuum.Reflection.positive_channel

end TwistedVacuum
end
