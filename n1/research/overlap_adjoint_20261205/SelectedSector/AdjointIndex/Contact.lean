import AdjointIndex.Selection

/-! The whole two-point cofactor is the vacuum times the charge contact plus the opposite-Weyl term. The proof at singular fields does not divide by a Pfaffian. -/
namespace XuGap.AdjointIndex
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
open KernelOrder (nullity)
open OrderedBound (length)
open TwoCofactor (opposite)
variable (f g : Slot n → ℂ)
local notation "C" => charge (n:=n)
local notation "Γ" => chir (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "Z" => ModeProduct.density β U 0
local notation "V" => vacuum U masslessTuning

theorem trivial (d : nullity U = 0) : P = 0 := by
  have e (i : Slot n) : ModeProduct.spectrum D i ≠ 0 := by
    intro h
    have v : 0 < nullity U := Finset.card_pos.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
    exact v.ne' d
  rw [PairedCells.diagonal]
  simp [PowerTrace.along,e]

theorem split (d : nullity U = 0) :
    R * star D * star C = opposite U + star C := by
  rw [TwoCofactor.opposite,mul_sub,TwoCofactor.inverse,trivial U d,sub_zero,sub_mul,
    one_mul,sub_add_cancel]

include z lo even hβ

theorem vacuum_zero (d : nullity U ≠ 0) : V = 0 := by
  rw [← fieldWord_empty]
  exact small β U z lo even hβ _ d (by decide)

theorem cofactor :
    W ![f,g] = (f ⬝ᵥ (g ᵥ* (opposite U + star C))) * V := by
  by_cases d : nullity U = 0
  · have y := TwoCofactor.cofactor β U z masslessTuning f (g ᵥ* (R * star D * star C))
    rwa [vecMul_vecMul,TwoCofactor.solves,trivial U d,sub_zero,vecMul_one,split U d] at y
  rw [small β U z lo even hβ _ d (by decide),vacuum_zero β U z lo even hβ d,mul_zero]

omit z in
theorem weighted :
    (G:ℂ) * W ![f,g] = (Z:ℂ) * (f ⬝ᵥ (g ᵥ* (opposite U + star C))) := by
  by_cases h : G = 0
  · simp [ModeProduct.density,h]
  rw [cofactor β U h lo even hβ f g,ModeProduct.density,ModeProduct.vacuum_zero β U h lo even,
    Complex.ofReal_mul,show V = ((V).re:ℂ) from MassPair.real β U h _,Complex.ofReal_re]
  ring

end

/-! Either common chirality gives only the charge contact, with its original sign. The charge is unitary in the physical slot norm. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
open KernelOrder (nullity)
open OrderedBound (length)
open TwoCofactor (opposite)
variable (f g : Slot n → ℂ)
local notation "C" => charge (n:=n)
local notation "Γ" => chir (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "Z" => ModeProduct.density β U 0
local notation "V" => vacuum U masslessTuning
open WeylMaximum (weyl)
variable (i : Fin 2)

include z in
theorem odd_zero (a : f ᵥ* weyl n i = f) (b : g ᵥ* weyl n i = g) :
    f ⬝ᵥ (g ᵥ* opposite U) = 0 := by
  have e := TwoCofactor.exchange β U z
  fin_cases i
  · have p := (WeylMaximum.plus f).mp a
    have q := (WeylMaximum.plus g).mp b
    apply TwoCofactor.orthogonal _ _ p
    rw [vecMul_vecMul,← neg_neg (opposite U * Γ),← e,vecMul_neg,← vecMul_vecMul,q]
  have p := (WeylMaximum.minus f).mp a
  have q := (WeylMaximum.minus g).mp b
  rw [dotProduct_comm]
  refine TwoCofactor.orthogonal _ _ ?_ p
  rw [vecMul_vecMul,← neg_neg (opposite U * Γ),← e,vecMul_neg,← vecMul_vecMul,q,
    neg_vecMul,neg_neg]

include lo even hβ

include z in
theorem contact (a : f ᵥ* weyl n i = f) (b : g ᵥ* weyl n i = g) :
    W ![f,g] = (f ⬝ᵥ (g ᵥ* star C)) * V := by
  rw [cofactor β U z lo even hβ,vecMul_add,dotProduct_add,odd_zero β U z f g i a b,zero_add]

theorem bound (F : Fin 2 → Slot n → ℂ) (h : ∀ j, F j ᵥ* weyl n i = F j) :
    ‖(G:ℂ) * W F‖ ≤ Z * ∏ j, length (F j) := by
  by_cases v : G = 0
  · simp [v,ModeProduct.density]
  have a := weighted β U lo even hβ (F 0) (F 1)
  rw [show ![F 0,F 1] = F by funext j; fin_cases j <;> rfl, vecMul_add,dotProduct_add,
    odd_zero β U v (F 0) (F 1) i (h 0) (h 1),zero_add] at a
  rw [a,norm_mul,Complex.norm_of_nonneg (ModeProduct.nonnegative_density _ _ _),Fin.prod_univ_two]
  refine mul_le_mul_of_nonneg_left ((WeylMaximum.dual _ _).trans ?_)
    (ModeProduct.nonnegative_density _ _ _)
  refine mul_le_mul_of_nonneg_left ((OrderedBound.right _ _).trans ?_) (OrderedBound.positive _)
  rw [norm_star,BareBound.op_one PowerTrace.charge_unitary,one_mul]

end

end
end XuGap.AdjointIndex
#print axioms XuGap.AdjointIndex.trivial
#print axioms XuGap.AdjointIndex.split
#print axioms XuGap.AdjointIndex.vacuum_zero
#print axioms XuGap.AdjointIndex.cofactor
#print axioms XuGap.AdjointIndex.weighted
#print axioms XuGap.AdjointIndex.odd_zero
#print axioms XuGap.AdjointIndex.contact
#print axioms XuGap.AdjointIndex.bound
