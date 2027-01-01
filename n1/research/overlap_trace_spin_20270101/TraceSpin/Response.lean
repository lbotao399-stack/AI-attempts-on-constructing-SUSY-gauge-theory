import TraceSpin.Table

/-! The highest dotted response is the first variation of a true scalar. Its second variation pairs nontrivially with two distinct polarizations. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace TraceSpin

def minus := Tab.tw 1 1 (μb 0) (μb 1)

theorem minus_low : minus ∈ Low 6 := by
  have e : minus = two (ty 1 0 0 1 0) (ty 1 0 0 0 1) := by
    rw [two_ty]
    simp only [mo,pow_one,pow_zero,one_mul,mul_one,minus]
  rw [e]
  exact two_low (by rw [ty_good]; norm_num) (by rw [ty_good]; norm_num)
    (by norm_num [Ty.wt_eq,ty])

theorem first : Qb 1 minus = V - W := by
  have e : Qb 1 minus = Tab.tw 3 1 (μb 1 * μb 0) (μb 1) - Tab.tw 1 3 (μb 0) (μb 1 * μb 1) := by
    simp only [minus,Tab.tw,lt1,lt3,map_sum,Qb_mul,Qb_lamb,par_lamb,neg_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  rw [e,tw_swap 3 1,show sn 3 1 = 1 by simp [sn],one_smul,mul_comm (μb 1) (μb 0),← sq]
  simp only [V,W,mo,pow_one,pow_zero,one_mul,mul_one]

theorem active : Qb 0 (V-W) ≠ 0 := by
  have e : Qb 0 (V-W) =
      Tab.tw 3 3 (μb 0 * μb 1) (μb 0 * μb 1) - Tab.tw 3 3 (μb 0 * μb 0) (μb 1 ^ 2) := by
    simp only [V,W,mo,pow_zero,pow_one,one_mul,mul_one,Tab.tw,lt1,lt3,map_sub,map_sum,Qb_mul,
      Qb_lamb,Qb_Fbar,mul_zero,zero_add]
  rw [e]
  intro h
  let x : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim 0 ![1,0]
  let y : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim 0 ![0,1]
  have p := congrArg (T33 x y) h
  rw [map_sub,T33_tw,T33_tw,map_zero] at p
  norm_num [μb,x,y] at p

end TraceSpin

#print axioms TraceSpin.minus_low
#print axioms TraceSpin.first
#print axioms TraceSpin.active
