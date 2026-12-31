import LatticeSymm.Clifford

/-! Matrix action on columns of labels. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

variable {I J K L N : Type} [Fintype J] [Fintype K] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup N] [Module ℂ N]

def act (A : Matrix I J ℂ) (v : J → L) (i : I) : L := ∑ j, A i j • v j

theorem act_mul (A : Matrix I J ℂ) (B : Matrix J K ℂ) (v : K → L) (i : I) :
    act (A * B) v i = act A (act B v) i := by
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem act_scale (z : ℂ) (A : Matrix I J ℂ) (v : J → L) (i : I) :
    act (z • A) v i = z • act A v i := by
  simp only [act, Matrix.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

theorem act_weights (A : Matrix I J ℂ) (v : J → L) (z : ℂ) (i : I) :
    act A (fun j => z • v j) i = z • act A v i := by
  simp only [act, Finset.smul_sum, smul_comm _ z]

theorem act_sum (A : Matrix I J ℂ) (v : K → J → L) (i : I) :
    act A (fun j => ∑ k, v k j) i = ∑ k, act A (v k) i := by
  simp only [act, Finset.smul_sum]
  exact Finset.sum_comm

theorem act_map (f : L →ₗ[ℂ] N) (A : Matrix I J ℂ) (v : J → L) (i : I) :
    f (act A v i) = act A (fun j => f (v j)) i := by simp only [act, map_sum, map_smul]

theorem act_proj (v : Fin 4 → L) (i : Fin 2) : act proj v i = v (upper i) := by
  simp [act, proj]

theorem act_upper {ρ σ : Fin 4} {κ : SL2 × SL2} (h : ρ ≠ σ) (l : IsLift ρ σ κ) (v : Fin 4 → L) (i : Fin 2) :
    act (spinT ρ σ) v (upper i) = ∑ j, (κ.1⁻¹).1 i j • v (upper j) := by
  rw [← act_proj (act (spinT ρ σ) v), ← act_mul, upper_spin h l, act_mul,
    show act proj v = fun j => v (upper j) from funext (act_proj v)]
  rfl

theorem act_gamma {ρ σ : Fin 4} (h : ρ ≠ σ) (ν : Fin 4) (v : Fin 4 → L) (i : Fin 4) :
    act (gammaSpin ν) (act (spinT ρ σ) v) i =
      (dirSign σ ν : ℂ) • act (spinT ρ σ) (act (gammaSpin (Equiv.swap ρ σ ν)) v) i := by
  rw [← act_mul, gamma_turn h, act_scale, act_mul]

end LatticeSymm

#print axioms LatticeSymm.act_mul
#print axioms LatticeSymm.act_scale
#print axioms LatticeSymm.act_weights
#print axioms LatticeSymm.act_sum
#print axioms LatticeSymm.act_map
#print axioms LatticeSymm.act_proj
#print axioms LatticeSymm.act_upper
#print axioms LatticeSymm.act_gamma
