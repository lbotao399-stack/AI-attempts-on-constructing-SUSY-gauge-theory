import ConnectedGas.OneList

/-! The ordered expansion of each exterior power. No commutation, distinctness or parity of the summands is assumed. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open CanonicalBlocks
variable {S I : Type} [DecidableEq S] {n : ℕ}
    (seqs : I → List S) (v : I → ℂ)

def sequenceOf (u : Fin n → I) : List S := (List.ofFn u).flatMap seqs

theorem wedge_append (p r : List S) : wedge (p++r) = wedge p * wedge r := by
  rw [wedge,List.map_append,List.prod_append]
  rfl

variable [Fintype I]

def polynomial := ∑ i, v i • wedge (seqs i)

theorem power (n : ℕ) :
    polynomial seqs v ^ n =
      ∑ u : Fin n → I, (∏ i, v (u i)) • wedge (sequenceOf seqs u) := by
  induction n with
  | zero => simp [sequenceOf,wedge]
  | succ n ih =>
    rw [pow_succ',ih,polynomial,Finset.sum_mul,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_mul_smul_comm,Fin.prod_univ_succ,sequenceOf,sequenceOf,List.ofFn_succ,
      List.flatMap_cons,wedge_append]
    simp only [Fin.consEquiv_apply, Fin.cons_succ, Fin.cons_zero]

def seriesTerm (n : ℕ) : space S := ((n.factorial:ℂ)⁻¹) • (polynomial seqs v)^n

theorem extract (read : space S →ₗ[ℂ] ℂ) (n : ℕ) :
    read (seriesTerm seqs v n) =
      ∑ u : Fin n → I, (∏ i, v (u i)) * read (wedge (sequenceOf seqs u)) / (n.factorial:ℂ) := by
  rw [seriesTerm,power,map_smul,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,mul_comm]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.sequenceOf
#print axioms XuGap.ConnectedGas.wedge_append
#print axioms XuGap.ConnectedGas.polynomial
#print axioms XuGap.ConnectedGas.power
#print axioms XuGap.ConnectedGas.seriesTerm
#print axioms XuGap.ConnectedGas.extract
