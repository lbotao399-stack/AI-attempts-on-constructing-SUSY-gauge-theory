import AxialCurrent.Detector

/-! A single free scalar separates the two mass columns. We retain the colour sum, the order of the odd letters and the sign of the dotted differential. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace ChiralAlignment

def left : Alg := Tab.tw 0 0 (μ 0) (μ 1)
def right : Alg := Tab.tw 1 1 (μb 0) (μb 1)

def probe (x y : Fin 2 ⊕ Fin 2 → ℂ) : Alg →ₗ[ℂ] ℂ :=
  Tab.eps.toLinearMap ∘ₗ annE (vl 3 0 y) ∘ₗ annO (vl 1 0 x)

theorem probe_odd_even (x y : Fin 2 ⊕ Fin 2 → ℂ) (p q : Spin) :
    probe x y (Tab.tw 1 3 p q) = MvPolynomial.aeval x p * MvPolynomial.aeval y q := by
  rw [Tab.tw,map_sum,Fin.sum_univ_three]
  refine (congrArg₂ _ (congrArg₂ _ (oe2 _ _ _ _) (oe2 _ _ _ _)) (oe2 _ _ _ _)).trans ?_
  simp [vl]

theorem left_closed (i : Fin 2) : Qb i left = 0 := by
  simp only [left,Tab.tw,lt0,map_sum,Qb_mul,Qb_lam,mul_zero,zero_mul,add_zero,Finset.sum_const_zero]

theorem right_image : Qb 1 right =
    Tab.tw 1 3 (μb 1) (μb 1 * μb 0) - Tab.tw 1 3 (μb 0) (μb 1 * μb 1) := by
  have oe (c p q) : Fbar c p * lamb c q = lamb c q * Fbar c p := ev_od _ _
  simp only [right,Tab.tw,lt1,lt3,map_sum,Qb_mul,Qb_lamb,par_lamb,neg_mul,oe,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by abel

def reading : Alg →ₗ[ℂ] ℂ :=
  probe (Sum.elim ![0,0] ![1,0]) (Sum.elim ![0,0] ![0,1])

theorem right_value : reading (Qb 1 right) = -1 := by
  rw [right_image,map_sub,reading,probe_odd_even,probe_odd_even]
  norm_num [μb]

theorem value (a b : ℂ) : reading (Qb 1 (a • left + b • right)) = -b := by
  rw [map_add,map_smul,map_smul,left_closed,smul_zero,zero_add,map_smul,right_value]
  simp

end ChiralAlignment

#print axioms ChiralAlignment.probe_odd_even
#print axioms ChiralAlignment.left_closed
#print axioms ChiralAlignment.right_image
#print axioms ChiralAlignment.right_value
#print axioms ChiralAlignment.value
