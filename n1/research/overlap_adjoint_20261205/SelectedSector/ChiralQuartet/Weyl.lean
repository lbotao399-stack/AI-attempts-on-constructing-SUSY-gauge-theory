import ChiralQuartet.Limit

/-! Exact separation of the full four-row word into the complementary Wick term and the nullity-four term. On a common Weyl space the former is pure contact. -/
namespace XuGap.ChiralQuartet
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open Filter Topology
open Polynomial (X)
open KernelOrder (nullity)

include z lo even hβ in
theorem full :
    W ![f,g,h,k] = pairing 1 L f g h k * V +
      (if nullity U = 4 then pairing 1 (P * star C) f g h k * ((p).coeff 2:ℂ) else 0) := by
  by_cases d : nullity U = 0
  · have a : L * majoranaMatrix U masslessTuning = 1 := by
      rw [TwoCofactor.solves,AdjointIndex.trivial U d,sub_zero]
    have y := contract β U z f g h k masslessTuning _ _ a
    simpa only [vecMul_one,d,show ¬ (0:ℕ) = 4 by decide,if_false,add_zero] using y
  rw [singular β U z lo even hβ f g h k d,AdjointIndex.vacuum_zero β U z lo even hβ d,
    mul_zero,zero_add]
  split
  · rfl
  have s := AdjointIndex.singular β U z lo even hβ d
  have t := KernelOrder.twice β U z lo even
  rw [KernelOrder.earlier U 2 (by omega),Complex.ofReal_zero,mul_zero]

include lo even hβ in
theorem weighted :
    (gaugeDensity β U:ℂ) * W ![f,g,h,k] =
      (ModeProduct.density β U 0:ℂ) * pairing 1 L f g h k +
      (KernelOrder.density β U 2:ℂ) * pairing 1 (P * star C) f g h k := by
  by_cases a : gaugeDensity β U = 0
  · simp [ModeProduct.density,KernelOrder.density,MassPolynomial.density,a]
  have t : V = ((V).re:ℂ) := MassPair.real β U a _
  rw [full β U a lo even hβ,ModeProduct.density,ModeProduct.vacuum_zero β U a lo even,
    t,Complex.ofReal_re,Complex.ofReal_mul]
  by_cases d : nullity U = 4
  · rw [if_pos d,KernelOrder.equal β U 2 d,MassPolynomial.density,Complex.ofReal_mul]
    ring
  rw [if_neg d,KernelOrder.outside β U 2 d,Complex.ofReal_zero]
  ring

end

/-! For four rows in the same Weyl space the connected term with all contact pairings removed is supported on the nullity-four layer. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open Filter Topology
open Polynomial (X)
open KernelOrder (nullity)
open WeylMaximum (weyl)
variable (i : Fin 2) (a : f ᵥ* weyl n i = f) (b : g ᵥ* weyl n i = g)
    (c : h ᵥ* weyl n i = h) (e : k ᵥ* weyl n i = k)

include z a b c e in
theorem replace (d : nullity U = 0) :
    pairing 1 L f g h k = pairing 1 (star C) f g h k := by
  simp only [AdjointIndex.split U d,pairing,vecMul_one,vecMul_add,dotProduct_add,
    AdjointIndex.odd_zero β U z h k i c e,AdjointIndex.odd_zero β U z f g i a b,
    AdjointIndex.odd_zero β U z f k i a e,AdjointIndex.odd_zero β U z h g i c b,
    AdjointIndex.odd_zero β U z g k i b e,AdjointIndex.odd_zero β U z f h i a c,zero_add]

include lo even hβ a b c e in
theorem chiral :
    (gaugeDensity β U:ℂ) * W ![f,g,h,k] =
      (ModeProduct.density β U 0:ℂ) * pairing 1 (star C) f g h k +
      (KernelOrder.density β U 2:ℂ) * pairing 1 (P * star C) f g h k := by
  rw [weighted β U lo even hβ]
  by_cases z : gaugeDensity β U = 0
  · simp [ModeProduct.density,z]
  by_cases d : nullity U = 0
  · rw [replace β U z f g h k i a b c e d]
  have y : ModeProduct.density β U 0 = 0 := by
    rw [← KernelOrder.base β U lo even,KernelOrder.outside β U 0 d]
  rw [y,Complex.ofReal_zero,zero_mul,zero_mul]

end

end
end XuGap.ChiralQuartet
#print axioms XuGap.ChiralQuartet.full
#print axioms XuGap.ChiralQuartet.weighted
#print axioms XuGap.ChiralQuartet.replace
#print axioms XuGap.ChiralQuartet.chiral
