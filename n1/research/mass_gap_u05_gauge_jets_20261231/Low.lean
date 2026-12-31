import TensorJets.Spectrum

/-! # Pure gauge words of weight at most six -/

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

/-! At physical dimension three every surviving polynomial has a gluino factor. -/

def colorSum : Module.End ℂ Raw :=
  LinearMap.id + (turn (halfTurn 0)).toLinearMap +
    (turn (halfTurn 1)).toLinearMap + (turn (halfTurn 2)).toLinearMap

theorem single_turn (a c : Fin 3) (x : Letter) :
    turn (halfTurn c) (FreeAlgebra.ι ℂ (x,a)) =
      (if a = c then (1:ℂ) else -1) • FreeAlgebra.ι ℂ (x,a) := by
  simp only [turn, FreeAlgebra.lift_ι_apply, adj_halfTurn]
  rw [Finset.sum_eq_single a]
  · split_ifs <;> simp_all
  · intro b _ hb
    rw [if_neg hb.symm]
    simp
  simp

theorem color_single (p : Factor) : colorSum (word [p]) = 0 := by
  obtain ⟨x,a⟩ := p
  rw [word_one]
  simp only [colorSum, LinearMap.add_apply,LinearMap.id_apply,
    AlgHom.toLinearMap_apply,single_turn]
  fin_cases a <;> simp

theorem four_if_even (p : Factor) (h : TotalJets.count p = 0) : 4 ≤ p.1.weight := by
  obtain ⟨_ | _, a⟩ := p
  · simp [Letter.weight]
  rw [count_gluino] at h
  contradiction

theorem pure_trace (h : P ∈ rawDim 6) : colorSum (bosons P) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,e,w,rfl⟩ := h
    rw [bosons_word]
    split
    · rename_i t
      match l with
      | [] => contradiction
      | [p] => exact color_single p
      | p::q::xs =>
        rw [species_cons,species_cons] at t
        rw [cons_price,cons_price] at w
        have a := four_if_even p (by omega)
        have b := four_if_even q (by omega)
        omega
    exact map_zero _
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ a b => rw [map_add,map_add,a,b,zero_add]
  | smul c _ _ a => rw [map_smul,map_smul,a,smul_zero]

theorem pure_low (h : P ∈ polyDim 6) : bosons P = 0 := by
  have a := pure_trace h.1
  have t := (bosons_poly h).2
  simp only [colorSum,LinearMap.add_apply,LinearMap.id_apply,AlgHom.toLinearMap_apply,t] at a
  have e : (4:ℂ) • bosons P = 0 := by rw [← a]; module
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

theorem low_labels (hn : n ≤ 6) (v : V ∈ Label.dim n) : Z V = 0 := by
  obtain ⟨P,h,e⟩ := OneMap.dim_mono hn v
  apply Subtype.ext
  rw [Z_rep (V := V) (P := P) e.symm,pure_low h,map_zero]
  rfl

theorem Operators.exactness (A : Operators) : Syzygies := by
  intro n U h
  rcases le_or_gt n 6 with hn|hn
  · exact positive_exact h (fun k => low_labels hn (mem_vec.mp (show U ∈ vec n from h.1) k))
  exact A.high hn h

#print axioms TensorJets.colorSum
#print axioms TensorJets.single_turn
#print axioms TensorJets.color_single
#print axioms TensorJets.four_if_even
#print axioms TensorJets.pure_trace
#print axioms TensorJets.pure_low
#print axioms TensorJets.low_labels
#print axioms TensorJets.Operators.exactness

end TensorJets
end
