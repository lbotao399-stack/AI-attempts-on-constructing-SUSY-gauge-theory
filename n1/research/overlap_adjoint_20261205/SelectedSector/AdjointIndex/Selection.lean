import EvenEnvelope.Uniform
import LatticeLinks.Support

/-! Kernel multiplicity of the four-AP operator on the original gauge support. -/
namespace XuGap.AdjointIndex
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 OriginalMeasure
variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (g : gaugeDensity r.beta U ≠ 0)
include g

theorem four : 4 ∣ modeCount r U := by
  have h := LatticeLinks.four r U g
  rw [indexValue] at h
  obtain ⟨k,hk⟩ := minus_even r U g
  rw [← count_chiral r U g]
  omega

end

/-! The multiplicity read from the spectral projector equals the finite regulator kernel dimension. The equality holds before restriction to gauge support. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0

theorem range : LinearMap.range (P).mulVecLin = LinearMap.ker (D).mulVecLin := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,KernelOrder.kill,zero_mulVec]
  intro h
  rw [LinearMap.mem_ker,mulVecLin_apply] at h
  have e := congrArg (fun M : Op n => M *ᵥ v) (TwoCofactor.inverse U)
  simp only [← mulVec_mulVec,h,mulVec_zero,sub_mulVec,one_mulVec] at e
  exact ⟨v,(sub_eq_zero.mp e.symm).symm⟩

theorem multiplicity (r : ActualU1FiniteRegulator) (A : r.gaugeConfig) :
    KernelOrder.nullity A = OriginalMeasure.modeCount r A := by
  have h := KernelOrder.trace A
  rw [OriginalMeasure.trace_projection _ (PairedCells.projector A id 0),
    range,Complex.natCast_re] at h
  rw [OriginalMeasure.modeCount,fixed_massless_literal]
  exact_mod_cast h.symm

include z lo even hβ

theorem divisible : 4 ∣ KernelOrder.nullity U := by
  let r : ActualU1FiniteRegulator := ⟨⟨n,lo,even⟩,1,one_pos,β,hβ⟩
  exact (multiplicity r U).symm ▸ four r U z

end

/-! At a singular field no ordered word with fewer than four unrestricted rows survives. Pure zero-mode sources contribute only in degrees divisible by four. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0

open KernelOrder (nullity)
open OrderedBound (length)
open MeasureTheory
variable {k : ℕ} (F : Fin k → Slot n → ℂ) (s : Finset (Fin k)) (B : Fin k → ℝ)
    (b : ∀ i ∈ s, length (F i) ≤ B i)
    (e : ∀ i ∉ s, ∃ f : Slot n → ℂ, F i = f ᵥ* overlap U ∧ length f ≤ B i)

include lo even hβ

include z in
theorem order : Even (KernelOrder.orderAtZero U) := by
  have h := KernelOrder.twice β U z lo even
  have v := divisible β U z lo even hβ
  rw [even_iff_two_dvd]
  omega

include z in
theorem singular (d : nullity U ≠ 0) : 4 ≤ nullity U := by
  have v := divisible β U z lo even hβ
  omega

include z b e in
theorem mixed (d : nullity U ≠ 0) (p : s.card < 4) :
    fieldWord U masslessTuning k F = 0 := by
  apply ModeProduct.null β U z F s B b e
  exact Nat.lt_of_lt_of_le p (singular β U z lo even hβ d)

include z in
theorem small (d : nullity U ≠ 0) (p : k < 4) :
    fieldWord U masslessTuning k F = 0 :=
  mixed β U z lo even hβ F Finset.univ (fun i => length (F i))
    (fun _ _ => le_rfl) (fun i h => (h (Finset.mem_univ i)).elim) d (by simpa)

theorem odd_density (j : ℕ) (h : Odd j) : KernelOrder.density β U j = 0 := by
  by_cases g : gaugeDensity β U = 0
  · rw [← NestedWindows.coefficient β U lo even j]
    simp [NestedWindows.density,ModeProduct.density,g]
  apply KernelOrder.outside
  have w := divisible β U g lo even hβ
  obtain ⟨l,hl⟩ := h
  omega

theorem odd_moment (j : ℕ) (h : Odd j) : KernelOrder.moment (n:=n) β j = 0 := by
  simp only [KernelOrder.moment,fun A : Config n => odd_density β A lo even hβ j h,
    integral_zero]

theorem odd_maximum (a : ℝ) (ha : 0 < a) (j : ℕ) (h : Odd j) :
    MeasurableMaximum.maxima (n:=n) β a
      (NestedWindows.project (fun _ : Fin (2*j) => 0)) Set.univ 0 := by
  simpa only [odd_moment β lo even hβ j h,mul_zero,zero_div] using
    NestedWindows.kernel (n:=n) β lo even a ha hβ j

end

end
end XuGap.AdjointIndex
#print axioms XuGap.AdjointIndex.four
#print axioms XuGap.AdjointIndex.range
#print axioms XuGap.AdjointIndex.multiplicity
#print axioms XuGap.AdjointIndex.divisible
#print axioms XuGap.AdjointIndex.order
#print axioms XuGap.AdjointIndex.singular
#print axioms XuGap.AdjointIndex.mixed
#print axioms XuGap.AdjointIndex.small
#print axioms XuGap.AdjointIndex.odd_density
#print axioms XuGap.AdjointIndex.odd_moment
#print axioms XuGap.AdjointIndex.odd_maximum
