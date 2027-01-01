import AxialCurrent.Weight

/-! Two independent even annihilations detect the even term of the highest supercurrent variation. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace AxialCurrent

def test (x y : Fin 2 ⊕ Fin 2 → ℂ) : Alg →ₗ[ℂ] ℂ :=
  Tab.eps.toLinearMap ∘ₗ annE (vl 2 0 y) ∘ₗ annE (vl 3 0 x)

theorem test_even (x y : Fin 2 ⊕ Fin 2 → ℂ) (p q : Spin) :
    test x y (Tab.tw 3 2 p q) = MvPolynomial.aeval x p * MvPolynomial.aeval y q := by
  rw [Tab.tw, map_sum, Fin.sum_univ_three]
  refine (congrArg₂ _ (congrArg₂ _ (ee2 _ _ _ _) (ee2 _ _ _ _)) (ee2 _ _ _ _)).trans ?_
  simp [vl]

theorem test_odd (x y : Fin 2 ⊕ Fin 2 → ℂ) (p q : Spin) :
    test x y (Tab.tw 1 0 p q) = 0 := by
  have z (l m : Lett) : annE (vl 3 0 x) (od l * od m : Alg) = 0 := by
    simp [annE_od,annE1]
  rw [test,LinearMap.comp_apply,LinearMap.comp_apply,Tab.tw,map_sum]
  have v (c : Fin 3) : annE (vl 3 0 x) (lt 1 c p * lt 0 c q) = 0 := z _ _
  simp only [v,Finset.sum_const_zero,map_zero]

theorem active : Qb 1 high ≠ 0 := by
  have e : Qb 1 high =
      Tab.tw 3 2 (μb 1 * μb 1) (μ 1 ^ 2) - Tab.tw 1 0 (μb 1) (μb 1 * μ 1 ^ 2) := by
    simp only [high,mo,pow_zero,pow_one,one_mul,mul_one,Tab.tw,lt1,lt2,lt3,lt0,map_sum,
      Qb_mul,Qb_lamb,Qb_Ff,par_lamb,neg_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  intro h
  let x : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0,1] ![0,1]
  have p := congrArg (test x x) h
  rw [e,map_sub,test_odd,test_even,map_zero] at p
  norm_num [x,μb,μ] at p

end AxialCurrent

#print axioms AxialCurrent.test_even
#print axioms AxialCurrent.test_odd
#print axioms AxialCurrent.active
