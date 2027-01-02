import WeylMaximum.Least

/-! The actual massless two-source density is bounded by the original vacuum density times the odd inverse at the least Gram eigenvalue. Both Weyl cutoffs must reach it. -/
namespace XuGap.WeylMaximum
noncomputable section
open scoped BigOperators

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
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2

def density := if Real.sqrt x ≤ t₀ then Z * r else 0

theorem nonnegative : 0 ≤ density β U b := by
  unfold density
  split
  · exact mul_nonneg (ModeProduct.nonnegative_density _ _ _) (Real.sqrt_nonneg _)
  exact le_rfl

theorem borel : Measurable (fun A : Config n => density β A b) := by
  have a : Measurable (fun A : Config n => ratio (least A)) :=
    (measurable.inv).mul (measurable_const.sub measurable)
  exact Measurable.ite
    (measurableSet_le (Real.continuous_sqrt.measurable.comp measurable) measurable_const)
    ((ModeProduct.borel β 0).mul (Real.continuous_sqrt.measurable.comp a)) measurable_const

theorem norm_bound (p : 0 < x) (g : gaugeDensity β U ≠ 0) : ‖B‖ ≤ r := by
  have y : 0 ≤ ratio x :=
    mul_nonneg (inv_nonneg.mpr p.le) (sub_nonneg.mpr (interval U).2)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [pow_two,← CStarRing.norm_self_mul_star,TwoCofactor.spectrum β U g,
    ModeProduct.evaluate,Real.sq_sqrt y]
  refine PowerTrace.norm_along _ _ y fun i => ?_
  rw [abs_of_nonneg (TwoCofactor.positive U i)]
  exact TwoCofactor.decreasing p (lower U i)
    (ModeProduct.interval D (ModeProduct.dirac U) i)

include z lo even in
theorem value (p : f ᵥ* Γ = f) (q : g ᵥ* Γ = -g) :
    (G : ℂ) * W ![f,g] = (Z : ℂ) * (f ⬝ᵥ (g ᵥ* B)) := by
  rw [TwoCofactor.opposite_word β U z f g even p q,ModeProduct.density,
    ModeProduct.vacuum_zero β U z lo even,Complex.ofReal_mul,
    show vacuum U masslessTuning = ((vacuum U masslessTuning).re:ℂ)
      from MassPair.real β U z _,Complex.ofReal_re]
  ring

theorem outside (p : t₀ < Real.sqrt x) (F : Y)
    (s : ∀ i, F i ᵥ* NestedWindows.project b U i = F i) : W F = 0 := by
  by_contra y
  obtain ⟨a,h⟩ := NestedWindows.distinct U b F s y
  have w (i : Fin 2) := (Real.sqrt_le_sqrt (lower U (a i))).trans
    (Finset.mem_filter.mp (h i)).2
  exact p.not_ge (le_min (w 0) (w 1))

include lo even in
theorem upper (F : Y) (a : ∀ i, length (F i) ≤ 1)
    (s : ∀ i, F i ᵥ* project b U i = F i) :
    ‖(G : ℂ) * W F‖ ≤ density β U b := by
  obtain ⟨p,q,t⟩ := (fixed U b F).mp s
  by_cases h : Real.sqrt x ≤ t₀
  · rw [density,if_pos h]
    by_cases e : G = 0
    · simp [e,ModeProduct.density]
    have y : (G:ℂ)*W F = (Z:ℂ) * (F 0 ⬝ᵥ (F 1 ᵥ* B)) := by
      have u := value β U e lo even (F 0) (F 1) q t
      rwa [show ![F 0,F 1] = F by funext i; fin_cases i <;> rfl] at u
    rw [y,norm_mul,Complex.norm_of_nonneg (ModeProduct.nonnegative_density _ _ _)]
    rcases (interval U).1.eq_or_lt with v|v
    · rw [singular β U v.symm,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ((dual _ _).trans ?_)
      (ModeProduct.nonnegative_density β U 0)
    refine (mul_le_of_le_one_left (OrderedBound.positive _) (a 0)).trans
      ((OrderedBound.right (F 1) B).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) (a 1)).trans (norm_bound β U v e)
  rw [density,if_neg h,outside U b (lt_of_not_ge h) F p,mul_zero,norm_zero]

end

/-! A nonzero least-mode row remains a least-mode row after chirality splitting or conjugation of the odd response. -/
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
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2

def lowest := ∀ w : ℝ → ℝ, v ᵥ* cfc w L = (w x:ℂ) • v

theorem exists_lowest : ∃ w, w ≠ 0 ∧ lowest U w := by
  obtain ⟨i,h⟩ := index U
  let V := (frame D).val
  refine ⟨(star V) i,?_,fun w => ?_⟩
  · intro y
    have e : (star V) i ᵥ* V = (1 : Op n) i :=
      congrArg (fun H : Op n => H i) (frame D).property.1
    have t := congrFun e i
    rw [y,zero_vecMul,Pi.zero_apply,Matrix.one_apply_eq] at t
    exact zero_ne_one t
  have e : star V * cfc w L =
      diagonal (fun j => (w (d j):ℂ)) * star V := by
    rw [ModeProduct.evaluate]
    change star V * (V*diagonal _*star V) = _
    rw [← mul_assoc,← mul_assoc,(frame D).property.1,one_mul]
  funext j
  have y := congrArg (fun H : Op n => H i j) e
  rw [diagonal_mul] at y
  rw [h]
  exact y

theorem occupied (h : lowest U v) (p : Real.sqrt x ≤ t) :
    v ᵥ* P = v := by
  rw [PairedCells.cell,h]
  simp [splitAt,p]

include z

theorem project_low (h : lowest U v) : lowest U (v - v ᵥ* Γ) := by
  intro w
  rw [sub_vecMul,vecMul_vecMul,TwoCofactor.functions β U z,← vecMul_vecMul,
    h,smul_vecMul,smul_sub]

theorem star_eigen (h : lowest U v) : lowest U (star (v ᵥ* B)) := by
  intro w
  have e : (v ᵥ* B) ᵥ* (cfc w L)ᵀ = (w x : ℂ) • (v ᵥ* B) := by
    rw [vecMul_vecMul,← TwoCofactor.transport β U z,← vecMul_vecMul,h,smul_vecMul]
  have y := congrArg star e
  have a : star (cfc w L) = cfc w L := by
    rw [ModeProduct.evaluate]
    unfold PowerTrace.along
    rw [← map_star]
    congr 1
    ext i l
    by_cases u : i=l <;> simp [Matrix.star_apply,u,Ne.symm]
  rw [vecMul_transpose,star_mulVec,← star_eq_conjTranspose,a,star_smul,
    Complex.star_def,Complex.conj_ofReal] at y
  exact y

theorem flip (c : ℂ) (p : v ᵥ* Γ = c • v) :
    star (v ᵥ* B) ᵥ* Γ = (-star c) • star (v ᵥ* B) := by
  have e : (v ᵥ* B) ᵥ* Γᵀ = (-c) • (v ᵥ* B) := by
    rw [ActualU2SpinReality.chir_transpose,vecMul_vecMul,← neg_neg (B * Γ),
      ← TwoCofactor.exchange β U z,vecMul_neg,← vecMul_vecMul,p,smul_vecMul,neg_smul]
  have y := congrArg star e
  rw [vecMul_transpose,star_mulVec,← star_eq_conjTranspose,actual_chir_star,star_smul,star_neg] at y
  exact y

end

/-! At a positive odd response the least eigenspace contains a negative Weyl row. A purely positive starting row gives its partner by the odd cofactor. -/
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
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2

omit [NeZero n] in
theorem scale (y : ℝ) (h : 0 < y) :
    length ((y:ℂ)⁻¹ • v) = y⁻¹ * length v := by
  change length (fun i => (y:ℂ)⁻¹ * v i) = _
  rw [OrderedBound.scalar,norm_inv,Complex.norm_of_nonneg h.le]

theorem normalized (c : ℂ) (h : lowest U v) : lowest U (c • v) := by
  intro w
  rw [smul_vecMul,h,smul_comm]

include z

theorem response (h : lowest U v) : length (v ᵥ* B) = r * length v := by
  have y : 0 ≤ ratio x := mul_nonneg (inv_nonneg.mpr (interval U).1)
    (sub_nonneg.mpr (interval U).2)
  apply (pow_left_inj₀ (OrderedBound.positive _)
    (mul_nonneg (Real.sqrt_nonneg _) (OrderedBound.positive _)) (by decide : (2:ℕ) ≠ 0)).mp
  rw [PairedCells.square_norm,star_vecMul,← star_eq_conjTranspose,dotProduct_mulVec,
    vecMul_vecMul,TwoCofactor.spectrum β U z,h,smul_dotProduct,square,smul_eq_mul,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_pow,Real.sq_sqrt y]

theorem negative (a : 0 < r) :
    ∃ w, w ≠ 0 ∧ lowest U w ∧ w ᵥ* Γ = -w := by
  obtain ⟨w,y,t⟩ := exists_lowest U
  by_cases b : w - w ᵥ* Γ = 0
  · have p : w ᵥ* Γ = (1:ℂ) • w := by rw [one_smul]; exact (sub_eq_zero.mp b).symm
    have h := flip β U z w 1 p
    refine ⟨star (w ᵥ* B),?_,star_eigen β U z w t,by simpa using h⟩
    have v0 : 0 < length w := (OrderedBound.positive w).lt_of_ne
      (Ne.symm (mt (zero w).mp y))
    apply mt (zero _).mpr
    rw [OrderedBound.star_length,response β U z w t]
    exact (mul_pos a v0).ne'
  refine ⟨_,b,project_low β U z w t,?_⟩
  rw [sub_vecMul,vecMul_vecMul,actual_chir_sq,vecMul_one,neg_sub]

theorem unit_negative (a : 0 < r) :
    ∃ w, length w = 1 ∧ lowest U w ∧ w ᵥ* Γ = -w := by
  obtain ⟨w,y,t,p⟩ := negative β U z a
  have h := (OrderedBound.positive w).lt_of_ne (Ne.symm (mt (zero w).mp y))
  exact ⟨(length w:ℂ)⁻¹ • w,by rw [scale _ _ h,inv_mul_cancel₀ h.ne'],
    normalized U w _ t,by rw [smul_vecMul,p,smul_neg]⟩

end

end
end XuGap.WeylMaximum
#print axioms XuGap.WeylMaximum.density
#print axioms XuGap.WeylMaximum.nonnegative
#print axioms XuGap.WeylMaximum.borel
#print axioms XuGap.WeylMaximum.norm_bound
#print axioms XuGap.WeylMaximum.value
#print axioms XuGap.WeylMaximum.outside
#print axioms XuGap.WeylMaximum.upper
#print axioms XuGap.WeylMaximum.lowest
#print axioms XuGap.WeylMaximum.exists_lowest
#print axioms XuGap.WeylMaximum.occupied
#print axioms XuGap.WeylMaximum.project_low
#print axioms XuGap.WeylMaximum.star_eigen
#print axioms XuGap.WeylMaximum.flip
#print axioms XuGap.WeylMaximum.scale
#print axioms XuGap.WeylMaximum.normalized
#print axioms XuGap.WeylMaximum.response
#print axioms XuGap.WeylMaximum.negative
#print axioms XuGap.WeylMaximum.unit_negative
