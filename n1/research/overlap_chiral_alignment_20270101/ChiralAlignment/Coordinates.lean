import ChiralAlignment.Free

/-! The two ordered mass columns in the actual free model at doubled level six. Both readings are normalized on the original polynomials. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace ChiralAlignment

theorem low_left : left ∈ Low 6 := by
  have e : left = two (ty 0 1 0 0 0) (ty 0 0 1 0 0) := by rw [two_ty]; simp [mo,left]
  rw [e]
  exact two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt])

theorem low_right : right ∈ Low 6 := by
  have e : right = two (ty 1 0 0 1 0) (ty 1 0 0 0 1) := by rw [two_ty]; simp [mo,right]
  rw [e]
  exact two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt])

def x : freeM.X 6 := pr 6 left
def y : freeM.X 6 := pr 6 right

def pick : freeM.X 7 →ₗ[ℂ] ℂ := reading ∘ₗ inc 7
def detect : freeM.X 6 →ₗ[ℂ] ℂ := pick ∘ₗ freeM.δb 6 1

theorem pick_value (v : freeM.X 6) : detect v = reading (Qb 1 (inc 6 v)) := by
  change reading (inc 7 (dq 6 1 v)) = _
  rw [inc_dq grade colour']

theorem picks (a b : ℂ) : detect (a • x + b • y) = -b := by
  rw [pick_value,map_add,map_smul,map_smul,x,y,inc_pr low_left,inc_pr low_right,value]

theorem left_value : detect x = 0 := by simpa using picks 1 0
theorem right_exact : detect y = -1 := by simpa using picks 0 1

def first : freeM.X 6 →ₗ[ℂ] ℂ :=
  T00 (Sum.elim ![1,0] ![0,0]) (Sum.elim ![0,1] ![0,0]) ∘ₗ inc 6

theorem first_value : first x = 1 := by
  change T00 (Sum.elim ![1,0] ![0,0]) (Sum.elim ![0,1] ![0,0]) (inc 6 (pr 6 left)) = 1
  rw [inc_pr low_left,left,T00_tw]
  norm_num [μ]

theorem independent {a b : ℂ} (h : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have e := picks a b
  rw [h,map_zero,eq_neg_iff_add_eq_zero,zero_add] at e
  rw [e,zero_smul,add_zero] at h
  have u := congrArg first h
  rw [map_smul,first_value,map_zero,smul_eq_mul,mul_one] at u
  exact ⟨u,e⟩

end ChiralAlignment

#print axioms ChiralAlignment.low_left
#print axioms ChiralAlignment.low_right
#print axioms ChiralAlignment.pick_value
#print axioms ChiralAlignment.picks
#print axioms ChiralAlignment.left_value
#print axioms ChiralAlignment.right_exact
#print axioms ChiralAlignment.first_value
#print axioms ChiralAlignment.independent
