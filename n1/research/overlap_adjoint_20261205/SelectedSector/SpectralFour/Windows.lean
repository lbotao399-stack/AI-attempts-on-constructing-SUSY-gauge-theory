import SpectralFour.Counts

/-! The four lowest singular heights coincide. The optimized ordered bounds for zero through four unrestricted rows differ by explicit powers of this single height, with no division at zero. -/
namespace XuGap.SpectralFour
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
open ModeProduct (spectrum weight leading)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => fun i => weight (ModeProduct.spectrum (overlap U) i)
open WeylMaximum (least)
local notation "x" => WeylMaximum.least U
local notation "r" => weight (WeylMaximum.least U)
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2
local notation "Y" => ModeProduct.density β U 4

include z lo even hβ

theorem least_four : 4 ≤ (Finset.univ.filter (fun i => d i = x)).card := by
  have u := four β U z lo even hβ (fun t => t = x)
  obtain ⟨i,e⟩ := WeylMaximum.index U
  have w : 0 < (Finset.univ.filter (fun j => d j = x)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩⟩
  omega

theorem leading_four (k : ℕ) (h : k ≤ 4) :
    leading D k = leading D 4 * r^(4-k) := by
  obtain ⟨t,b,c⟩ := Finset.exists_subset_card_eq (least_four β U z lo even hβ)
  obtain ⟨u,a,e⟩ := Finset.exists_subset_card_eq (show k ≤ t.card by omega)
  have y (i) (g : i ∈ t) : v i = r := congrArg weight (Finset.mem_filter.mp (b g)).2
  have w (l : Finset (Slot n)) (z : l ⊆ t) : leading D l.card = ∏ i ∈ lᶜ, v i :=
    ModeProduct.exact_product D l r (Real.sqrt_nonneg _)
      (fun i g => (y i (z g)).le) (fun i _ => ModeProduct.monotone (WeylMaximum.lower U i))
  have m := w u a
  have f := w t (Finset.Subset.refl _)
  rw [e] at m
  rw [c] at f
  have l : tᶜ ⊆ uᶜ := Finset.compl_subset_compl.mpr a
  rw [m,f,← Finset.prod_sdiff l,mul_comm _ (∏ i ∈ tᶜ, v i)]
  congr 1
  have card : (uᶜ \ tᶜ).card = 4-k := by
    rw [Finset.card_sdiff_of_subset l,Finset.card_compl,Finset.card_compl,c,e]
    have p := Finset.card_le_univ t
    omega
  rw [← card,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => y i (by simpa using (Finset.mem_sdiff.mp hi).2)

omit z

theorem densities (k : ℕ) (h : k ≤ 4) : ModeProduct.density β U k = Y * r^(4-k) := by
  by_cases p : gaugeDensity β U = 0
  · simp [ModeProduct.density,p]
  rw [ModeProduct.density,ModeProduct.density,leading_four β U p lo even hβ k h,mul_assoc]

theorem two : M = Y * s := by
  rw [densities β U lo even hβ 2 (by decide)]
  exact congrArg (Y * ·) (Real.sq_sqrt (Real.sqrt_nonneg _))

theorem zero : Z = Y * x := by
  rw [densities β U lo even hβ 0 (by decide),Nat.sub_zero,
    ModeProduct.root (WeylMaximum.interval U).1]

theorem geometric : M^2 = Z * Y := by
  rw [two β U lo even hβ,zero β U lo even hβ,mul_pow,Real.sq_sqrt (WeylMaximum.interval U).1]
  ring

theorem inverse : M = Z / s := by
  rw [two β U lo even hβ,zero β U lo even hβ]
  rcases (WeylMaximum.interval U).1.eq_or_lt with p|p
  · simp [← p]
  apply (eq_div_iff (Real.sqrt_pos.mpr p).ne').mpr
  rw [mul_assoc,← pow_two,Real.sq_sqrt p.le]

end

/-! A window on two or four rows opens at the least singular value on the actual support. Its two-row maximum is the inverse moment with the original vacuum measure. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
open ModeProduct (spectrum weight leading)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => fun i => weight (ModeProduct.spectrum (overlap U) i)
open WeylMaximum (least)
local notation "x" => WeylMaximum.least U
local notation "r" => weight (WeylMaximum.least U)
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2
local notation "Y" => ModeProduct.density β U 4
open MeasureTheory
open NestedWindows (modes project)
open MeasurableMaximum (maxima)
variable (a : ℝ) (ha : 0 < a) (t : ℝ)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)

include lo even hβ

include z in
theorem window (k : ℕ) (p : 0 < k) (h : k ≤ 4) :
    k ≤ (modes U t).card ↔ s ≤ t := by
  rw [WeylMaximum.hit]
  have y : 4 ∣ (modes U t).card :=
    four β U z lo even hβ (fun y => Real.sqrt y ≤ t)
  omega

theorem lowest (k : ℕ) (p : 0 < k) (h : k ≤ 4) :
    NestedWindows.density β U (fun _ : Fin k => t) =
      if s ≤ t then ModeProduct.density β U k else 0 := by
  simp only [NestedWindows.density,NestedWindows.common,Set.indicator_apply,Set.mem_setOf_eq]
  by_cases u : gaugeDensity β U = 0
  · simp [ModeProduct.density,u]
  simp only [window β U u lo even hβ t k p h]

theorem same :
    NestedWindows.density β U (fun _ : Fin 2 => t) = WeylTail.inverse β U t := by
  rw [lowest β U lo even hβ t 2 (by decide) (by decide),inverse β U lo even hβ]
  rfl

include ha

theorem pair :
    maxima (n:=n) β a (project (fun _ : Fin 2 => t)) Set.univ
      (WeylTail.moment (n:=n) β a t) := by
  have y := NestedWindows.maximum (n:=n) β (fun _ : Fin 2 => t) monotone_const lo even
    (by decide) a ha hβ Set.univ
  rw [← NestedWindows.total,Measure.restrict_univ,show (2:ℕ)/2=1 by decide,pow_one] at y
  simpa only [fun A : Config n => same β A lo even hβ t,WeylTail.moment] using y

theorem quartet :
    maxima (n:=n) β a (project (fun _ : Fin 4 => t)) Set.univ
      (a^2 * (∫ A in {A : Config n | Real.sqrt (least A) ≤ t},
        ModeProduct.density β A 4 ∂law) / base) := by
  have y := NestedWindows.maximum (n:=n) β (fun _ : Fin 4 => t) monotone_const lo even
    (by decide) a ha hβ Set.univ
  rw [← NestedWindows.total,Measure.restrict_univ,show (4:ℕ)/2=2 by decide] at y
  have p : MeasurableSet {A : Config n | Real.sqrt (least A) ≤ t} :=
    measurableSet_le (Real.continuous_sqrt.measurable.comp WeylMaximum.measurable) measurable_const
  rw [← integral_indicator p]
  simpa only [fun A : Config n => lowest β A lo even hβ t 4 (by decide) (by decide),
    Set.indicator_apply,Set.mem_setOf_eq] using y

end

end
end XuGap.SpectralFour
#print axioms XuGap.SpectralFour.least_four
#print axioms XuGap.SpectralFour.leading_four
#print axioms XuGap.SpectralFour.densities
#print axioms XuGap.SpectralFour.two
#print axioms XuGap.SpectralFour.zero
#print axioms XuGap.SpectralFour.geometric
#print axioms XuGap.SpectralFour.inverse
#print axioms XuGap.SpectralFour.window
#print axioms XuGap.SpectralFour.lowest
#print axioms XuGap.SpectralFour.same
#print axioms XuGap.SpectralFour.pair
#print axioms XuGap.SpectralFour.quartet
