import WeightTurn.Symmetric
import WeightTurn.Finite

/-! Gauge averaging is unnecessary for the splitting. Each part commutes with every constant adjoint rotation before taking the classical quotient. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

open XuGap.ActualFiniteSU2OverlapU01

theorem colour (u : SU2) (P : Raw) :
    D (turn u P) = turn u (D P) := by
  induction P using FreeAlgebra.induction with
  | grade0 _ => simp only [AlgHom.commutes]
  | grade1 p =>
    simp only [D,turn,FreeAlgebra.lift_ι_apply,on_letter,map_sum,map_smul,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul _ _ a b => rw [map_mul,map_mul,a,b,map_mul,map_mul]

theorem gauge (u : SU2) (m : ℕ) (P : Raw) :
    piece m (turn u P) = turn u (piece m P) :=
  intertwine (turn u).toLinearMap (colour u) m P

theorem gauge_dim {n : ℕ} {P : Raw} (p : P ∈ polyDim n) (m : ℕ) :
    piece m P ∈ polyDim m :=
  ⟨cut_dim p.1 m,fun u => by rw [← gauge,p.2 u]⟩

theorem mirror (a : Fin 4) (P : Raw) :
    D (refl a P) = refl a (D P) := by
  induction P using FreeAlgebra.induction with
  | grade0 x => rw [refl_scalar,AlgHom.commutes,AlgHom.commutes,refl_scalar]
  | grade1 p =>
    rw [refl_ι,D,on_letter,map_smulₛₗ,map_pow,map_ofNat,refl_ι]
    obtain ⟨⟨ds,b,c⟩ | ⟨ds,i⟩,d⟩ := p
    · rw [reflFactor_curv,map_smul,on_letter,smul_comm]
    · simp only [reflFactor_gluino,map_smul,map_sum,on_letter,Letter.weight]
      rw [smul_comm ((2:ℂ)^(3 + 2 * ds.length)) (phase * sign a ds)]
      congr 1
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  | add _ _ g h => rw [map_add,map_add,g,h,map_add,map_add]
  | mul _ _ g h => rw [refl_mul,map_mul,g,h,map_mul,refl_mul]

theorem reflect (a : Fin 4) (m : ℕ) (P : Raw) :
    piece m (refl a P) = refl a (piece m P) :=
  intertwine (refl a) (mirror a) m P

end WeightTurn

#print axioms WeightTurn.colour
#print axioms WeightTurn.gauge
#print axioms WeightTurn.gauge_dim
#print axioms WeightTurn.mirror
#print axioms WeightTurn.reflect
