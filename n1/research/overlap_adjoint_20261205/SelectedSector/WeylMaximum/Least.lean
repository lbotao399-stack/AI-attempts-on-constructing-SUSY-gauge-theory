import TwoCofactor.Spectrum

/-! Duality, squared norms and intersections for the original Euclidean norm on source rows. -/
namespace XuGap.WeylMaximum
noncomputable section
open scoped BigOperators

section
open Matrix
open OrderedBound (length)
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (v w : ι → ℂ) (H K : Matrix ι ι ℂ)

omit [DecidableEq ι] in
theorem dual : ‖v ⬝ᵥ w‖ ≤ length v * length w := by
  have h := norm_inner_le_norm (𝕜:=ℂ) ((EuclideanSpace.equiv ι ℂ).symm (star w))
    ((EuclideanSpace.equiv ι ℂ).symm v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  change ‖v ⬝ᵥ star (star w)‖ ≤ length (star w) * length v at h
  rwa [star_star,OrderedBound.star_length,mul_comm] at h

omit [DecidableEq ι] in
theorem square : v ⬝ᵥ star v = ((length v ^ 2 : ℝ) : ℂ) := by
  rw [OrderedBound.length_sq,dotProduct,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.sq_norm]

omit [DecidableEq ι] in
theorem zero : length v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply dotProduct_star_self_eq_zero.mp
    rw [dotProduct_comm,square,h]
    norm_num
  intro h
  simp [h,OrderedBound.length]

omit [DecidableEq ι] in
theorem projection (s : star H = H) (u : H * H = H) (t : star K = K) (e : K*K = K) :
    v ᵥ* (H*K) = v ↔ v ᵥ* H = v ∧ v ᵥ* K = v := by
  constructor
  · intro h
    have a : v ᵥ* K = v := calc
      _ = (v ᵥ* (H*K)) ᵥ* K := by rw [h]
      _ = _ := by rw [vecMul_vecMul,mul_assoc,e,h]
    let y := v ᵥ* H - v
    have b : y ᵥ* H = 0 := by unfold y; rw [sub_vecMul,vecMul_vecMul,u,sub_self]
    have c : y ᵥ* K = 0 := by unfold y; rw [sub_vecMul,vecMul_vecMul,h,a,sub_self]
    have d : y ⬝ᵥ star (v ᵥ* H) = 0 := by
      rw [star_vecMul,← Matrix.star_eq_conjTranspose,s,dotProduct_mulVec,b,zero_dotProduct]
    have r : y ⬝ᵥ star v = 0 := by
      calc
        _ = y ⬝ᵥ star (v ᵥ* K) := by rw [a]
        _ = _ := by
          rw [star_vecMul,← Matrix.star_eq_conjTranspose,t,dotProduct_mulVec,c,zero_dotProduct]
    refine ⟨sub_eq_zero.mp (show y=0 from dotProduct_star_self_eq_zero.mp ?_),a⟩
    rw [dotProduct_comm]
    change y ⬝ᵥ star (v ᵥ* H - v) = 0
    rw [star_sub,dotProduct_sub,d,r,sub_zero]
  rintro ⟨a,b⟩
  rw [← vecMul_vecMul,a,b]

end

/-! The two prescribed slots have opposite grading and independent upper spectral thresholds. All constraints use the actual overlap. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ

def weyl (n : ℕ) (i : Fin 2) : Op n :=
  (1/2:ℂ) • (if i = 0 then 1 + chir else 1 - chir)

theorem self (i : Fin 2) : star (weyl n i) = weyl n i := by
  fin_cases i <;> simp [weyl,actual_chir_star]

theorem mul (i : Fin 2) : weyl n i * weyl n i = weyl n i := by
  fin_cases i <;> simp [weyl,mul_sub,sub_mul,
    mul_add,add_mul,actual_chir_sq] <;> module

omit [NeZero n] in
theorem plus : v ᵥ* weyl n 0 = v ↔ v ᵥ* Γ = v := by
  simp only [weyl,if_true,vecMul_smul,vecMul_add,vecMul_one]
  constructor
  · intro h
    have a := congrArg (fun w => (2:ℂ) • w) h
    simp only [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul,two_smul] at a
    exact add_left_cancel a
  intro h
  rw [h]
  module

omit [NeZero n] in
theorem minus : v ᵥ* weyl n 1 = v ↔ v ᵥ* Γ = -v := by
  simp only [weyl,if_neg (by decide : (1:Fin 2) ≠ 0),vecMul_smul,vecMul_sub,vecMul_one]
  constructor
  · intro h
    have a := congrArg (fun w => (2:ℂ) • w) h
    simp only [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul,two_smul,sub_eq_add_neg] at a
    exact neg_eq_iff_eq_neg.mp (add_left_cancel a)
  intro h
  rw [h]
  module

def project (A : Config n) (i : Fin 2) := NestedWindows.project b A i * weyl n i

theorem fixed (F : Y) :
    (∀ i, F i ᵥ* project b U i = F i) ↔
    (∀ i, F i ᵥ* NestedWindows.project b U i = F i) ∧
    F 0 ᵥ* Γ = F 0 ∧ F 1 ᵥ* Γ = - F 1 := by
  have a (i : Fin 2) := projection (F i) (NestedWindows.project b U i) (weyl n i)
    (PairedCells.self_adjoint U _ _) (PairedCells.projector U _ _) (self i) (mul i)
  simp only [project,a,forall_and]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h => ⟨(plus _).mp (h 0),(minus _).mp (h 1)⟩
  rintro ⟨p,q⟩ i
  fin_cases i
  · exact (plus _).mpr p
  exact (minus _).mpr q

theorem entries (i : Fin 2) (j l : Slot n) :
    Measurable (fun A => project b A i j l) :=
  Finset.measurable_fun_sum _ fun x _ => (NestedWindows.entries b i j x).mul_const _

end

/-! Borel measurability of the least singular height follows from the original projection trace. Zero is retained, including on fields of positive nullity. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ

def least := (Finset.univ.image d).min' (Finset.univ_nonempty.image _)

theorem index : ∃ i, least U = d i := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp
    ((Finset.univ.image d).min'_mem (Finset.univ_nonempty.image _))
  exact ⟨i,e.symm⟩

theorem lower (i : Slot n) : least U ≤ d i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem interval : 0 ≤ least U ∧ least U ≤ 1 := by
  obtain ⟨i,h⟩ := index U
  rw [h]
  exact ⟨ModeProduct.nonnegative D i,ModeProduct.interval D (ModeProduct.dirac U) i⟩

theorem hit : Real.sqrt (least U) ≤ t ↔ 1 ≤ (NestedWindows.modes U t).card := by
  change _ ↔ 0 < _
  rw [Finset.card_pos]
  constructor
  · intro h
    obtain ⟨i,e⟩ := index U
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ h⟩⟩
  rintro ⟨i,a⟩
  exact (Real.sqrt_le_sqrt (lower U i)).trans (Finset.mem_filter.mp a).2

theorem measurable : Measurable (fun A : Config n => least A) := by
  have a : Measurable (fun A : Config n => Real.sqrt (least A)) := by
    refine measurable_of_Iic fun x => ?_
    have e : (fun A : Config n => Real.sqrt (least A)) ⁻¹' Set.Iic x =
        NestedWindows.event n (fun _ : Fin 1 => x) := by
      ext A
      rw [NestedWindows.common]
      exact hit A x
    rw [e]
    exact NestedWindows.measurable _
  have y : (fun A : Config n => least A) = (fun A => Real.sqrt (least A) ^ 2) :=
    funext fun A => (Real.sq_sqrt (interval A).1).symm
  exact y.symm ▸ a.pow_const (2:ℕ)

theorem trivial (y : t < Real.sqrt (least U)) : P = 0 := by
  rw [PairedCells.diagonal]
  have h (i : Slot n) : splitAt t (d i) ≠ true := by
    intro e
    exact (y.trans_le (Real.sqrt_le_sqrt (lower U i))).not_ge (of_decide_eq_true e)
  simp [PowerTrace.along,h]

theorem singular (y : least U = 0) : ModeProduct.density β U 0 = 0 := by
  obtain ⟨i,e⟩ := index U
  have h : 0 < KernelOrder.nullity U := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm.trans y⟩⟩
  rw [ModeProduct.density,ModeProduct.vanish D 0 h,mul_zero]

end

end
end XuGap.WeylMaximum
#print axioms XuGap.WeylMaximum.dual
#print axioms XuGap.WeylMaximum.square
#print axioms XuGap.WeylMaximum.zero
#print axioms XuGap.WeylMaximum.projection
#print axioms XuGap.WeylMaximum.weyl
#print axioms XuGap.WeylMaximum.self
#print axioms XuGap.WeylMaximum.mul
#print axioms XuGap.WeylMaximum.plus
#print axioms XuGap.WeylMaximum.minus
#print axioms XuGap.WeylMaximum.project
#print axioms XuGap.WeylMaximum.fixed
#print axioms XuGap.WeylMaximum.entries
#print axioms XuGap.WeylMaximum.least
#print axioms XuGap.WeylMaximum.index
#print axioms XuGap.WeylMaximum.lower
#print axioms XuGap.WeylMaximum.interval
#print axioms XuGap.WeylMaximum.hit
#print axioms XuGap.WeylMaximum.measurable
#print axioms XuGap.WeylMaximum.trivial
#print axioms XuGap.WeylMaximum.singular
