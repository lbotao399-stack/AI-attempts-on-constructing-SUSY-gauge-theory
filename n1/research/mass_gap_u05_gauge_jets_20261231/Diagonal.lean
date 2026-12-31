import TensorJets.Operators

/-! # Elimination by a quadratic variation and two opposite shears -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeDag.OneMap DerivativeFields
variable {U : Current} {I : Finset (Fin 4)}
variable (A : Operators)

section
variable {d : ℕ}

/-! Diagonal quadratic pullbacks lower weight, with an explicit commutator at every order. -/

def Operators.fall (i : Fin 4) : ℕ → Module.End ℂ Label
  | 0 => LinearMap.id
  | d+1 => A.H i ∘ₗ Operators.fall i d

theorem Operators.fall_step (i : Fin 4) (d : ℕ) (V : Label) :
    A.fall i (d+1) V = A.H i (A.fall i d V) := by rw [Operators.fall]; rfl

theorem Operators.fall_level (i : Fin 4) (d : ℕ) (h : V ∈ Label.dim n) :
    A.fall i d V ∈ Label.dim (n-2*d) := by
  induction d with
  | zero => simpa only [mul_zero,Nat.sub_zero] using h
  | succ d ih =>
    rw [A.fall_step]
    exact OneMap.dim_mono (by omega : n-2*d-2 ≤ n-2*(d+1)) (A.H_level _ _ _ ih)

theorem Operators.fall_allowed (hi : i ∉ I) (d : ℕ) (h : V ∈ allowed I n) :
    A.fall i d V ∈ allowed I (n-2*d) := by
  induction d with
  | zero => simpa only [mul_zero,Nat.sub_zero] using h
  | succ d ih =>
    rw [A.fall_step, show n-2*(d+1) = n-2*d-2 by omega]
    exact A.H_allowed hi ih

theorem Operators.exchange (i : Fin 4) (d : ℕ) (V : Label) :
    A.fall i (d+1) (D i V) = D i (A.fall i (d+1) V) +
      ((d:ℂ)+1) • (A.X i i (A.fall i d V) + ((d:ℂ)/2) • A.fall i d V) := by
  induction d with
  | zero =>
    rw [A.fall_step, A.fall_step]
    simp only [Operators.fall,LinearMap.id_apply,A.H_D,if_true,Nat.cast_zero,zero_add,
      zero_div,zero_smul,add_zero,one_smul]
  | succ d ih =>
    rw [A.fall_step i (d+1),ih,map_add,A.H_D,if_pos rfl,map_smul,map_add,
      A.H_N,map_smul,A.fall_step i (d+1),A.fall_step i d,Nat.cast_succ]
    module

/-! Elimination of the count of the distinguished index modulo all permitted derivatives. -/

theorem Operators.shifted (hi : i ∉ I) (v : V ∈ Label.dim n)
    (h : D i V ∈ allowed I (n+2)) (g : A.fall i (d+1) V ∈ allowed I (n-2*(d+1))) :
    A.X i i (A.fall i d V) + ((d:ℂ)/2) • A.fall i d V ∈ allowed I (n-2*d) := by
  have p := A.fall_allowed hi (d+1) h
  rw [show n+2-2*(d+1) = n-2*d by omega,A.exchange] at p
  have rhs : D i (A.fall i (d+1) V) ∈ allowed I (n-2*d) := by
    by_cases e : 2*(d+1) ≤ n
    · have h' := D_allowed i g
      rwa [show n-2*(d+1)+2 = n-2*d by omega] at h'
    rw [low_zero (A.fall_level i (d+1) v) (by omega),map_zero]
    exact zero_mem _
  have ne : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have e := Submodule.smul_mem _ ((d:ℂ)+1)⁻¹ (sub_mem p rhs)
  rwa [add_sub_cancel_left,inv_smul_smul₀ ne] at e

theorem Operators.recover_fall (hi : i ∉ I) (v : V ∈ Label.dim n)
    (h : D i V ∈ allowed I (n+2)) (hd : 0 < d) :
    A.fall i d V ∈ allowed I (n-2*d) := by
  suffices ∀ b r : ℕ, 0 < r → n ≤ b + 2*r → A.fall i r V ∈ allowed I (n-2*r) from
    this n d hd (by omega)
  intro b
  induction b with
  | zero =>
    intro r _ g
    rw [low_zero (A.fall_level i r v) (by omega)]
    exact zero_mem _
  | succ b ih =>
    intro r hr g
    have e := A.shifted hi v h (ih (r+1) (by omega) (by omega))
    have pos : 0 < (r:ℝ)/2 := by positivity
    apply A.cancel hi pos
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using e

theorem Operators.diagonal (hi : i ∉ I) (v : V ∈ Label.dim n)
    (h : D i V ∈ allowed I (n+2)) : A.X i i V ∈ allowed I n := by
  have g := A.recover_fall hi v h (by decide : 0 < 1)
  have e := A.shifted (d := 0) hi v h g
  simpa only [Operators.fall,LinearMap.id_apply,Nat.cast_zero,zero_div,zero_smul,add_zero,
    mul_zero,Nat.sub_zero] using e

end

/-! Two opposite linear shears remove a second index count while keeping earlier columns empty. -/

theorem Operators.raise_mem (hi : i ∉ I) (hj : j ∉ I) (e : i ≠ j)
    (v : V ∈ Label.dim n) (h : D i V ∈ allowed I (n+2)) :
    A.X j i V ∈ allowed I n := by
  have a := A.X_allowed hj i h
  rw [A.X_D,if_neg e,add_zero] at a
  have b := A.diagonal hi (A.X_level j i _ _ v) a
  rw [A.N_up i j e] at b
  have c := sub_mem b (A.X_allowed hj i (A.diagonal hi v h))
  rwa [add_sub_cancel_left] at c

theorem Operators.lower_mem (hi : i ∉ I) (e : i ≠ j)
    (v : V ∈ Label.dim n) (h : D i V ∈ allowed I (n+2)) :
    A.X i j V ∈ allowed I n := by
  have m := A.X_allowed hi j (A.diagonal hi v h)
  rw [A.N_down i j e] at m
  apply A.cancel hi (show (0:ℝ)<1 from zero_lt_one)
  rwa [Complex.ofReal_one,one_smul]

theorem Operators.shear (hi : i ∉ I) (hj : j ∉ I) (v : V ∈ Label.dim n)
    (h : D i V ∈ allowed I (n+2)) : A.X j j V ∈ allowed I n := by
  rcases eq_or_ne i j with rfl | e
  · exact A.diagonal hi v h
  have m := sub_mem (A.X_allowed hi j (A.raise_mem hi hj e v h))
    (A.X_allowed hj i (A.lower_mem hi e v h))
  rw [A.switch i j e] at m
  have g := add_mem m (A.diagonal hi v h)
  rwa [sub_add_cancel] at g

#print axioms TensorJets.Operators.fall
#print axioms TensorJets.Operators.fall_step
#print axioms TensorJets.Operators.fall_level
#print axioms TensorJets.Operators.fall_allowed
#print axioms TensorJets.Operators.exchange
#print axioms TensorJets.Operators.shifted
#print axioms TensorJets.Operators.recover_fall
#print axioms TensorJets.Operators.diagonal
#print axioms TensorJets.Operators.raise_mem
#print axioms TensorJets.Operators.lower_mem
#print axioms TensorJets.Operators.shear

end TensorJets
end
