import WeylTail.Limit

/-! Each spectral group has even rank on gauge support. Its sign reflection has determinant one because it preserves the nonsingular charge form, also at zero mass. -/
namespace XuGap.EvenEnvelope
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open MeasureTheory
open ModeProduct (spectrum weight leading)
open CappedModes (envelope)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (g : gaugeDensity β U ≠ 0) (lo : 2 ≤ n) (even : Even n)
    (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (k : ℕ) (hk : Even k)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => fun i => weight (ModeProduct.spectrum (overlap U) i)
local notation "G" => gaugeDensity β U
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)

include g even in
theorem parity (p : ℝ → Prop) [DecidablePred p] :
    Even (Finset.univ.filter (fun i => p (d i))).card := by
  let w (x : ℝ) := if p x then (-1:ℝ) else 1
  have y := PairedCells.oriented β U g even w (fun x => by unfold w;split <;> norm_num)
  have e : (orderedMatrix (cfc w L)).det = (cfc w L).det :=
    Matrix.det_reindex_self (slotOrder n) _
  rw [e,ModeProduct.evaluate,PowerTrace.det_along,Complex.ofReal_eq_one] at y
  apply (neg_one_pow_eq_one_iff_even (show (-1:ℝ) ≠ 1 by norm_num)).mp
  rw [← Finset.prod_const,Finset.prod_filter]
  exact y

def below := Finset.univ.filter (fun i => v i < r)

include g even in
theorem even_count : Even (below U r).card :=
  parity β U g even (fun x => weight x < r)

include hr

theorem short (c : (below U r).card ≤ k) :
    envelope D r k = leading D (below U r).card * r^(below U r).card := by
  have l (i) (h : i ∈ below U r) : v i ≤ r := (Finset.mem_filter.mp h).2.le
  have h (i) (a : i ∈ (below U r)ᶜ) : r ≤ v i :=
    le_of_not_gt (fun b => Finset.mem_compl.mp a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩))
  rw [CappedModes.covered D r hr k c,CappedModes.dividing D _ r hr.le l h]

theorem long (c : k < (below U r).card) :
    envelope D r k = leading D k * r^k := by
  obtain ⟨s,t,e,b,l,h⟩ := ModeProduct.select D k (c.le.trans (Finset.card_le_univ _))
  have u : t ≤ r := by
    by_contra! y
    have p : below U r ⊆ s := by
      intro i a
      by_contra v0
      exact ((Finset.mem_filter.mp a).2).not_ge (y.le.trans (h i (Finset.mem_compl.mpr v0)))
    exact c.not_ge ((Finset.card_le_card p).trans_eq e)
  rw [← e,CappedModes.below D r hr s t b l h u]

include g even hk in
theorem maximum :
    ∃ j ≤ k, Even j ∧ envelope D r k = leading D j * r^j := by
  rcases le_or_gt (below U r).card k with h|h
  · exact ⟨_,h,even_count β U g even r,short U r hr k h⟩
  exact ⟨k,le_rfl,hk,long U r hr k h⟩

end

/-! On every gauge event, the capped mass lies between the greatest single even-degree integral and their sum. The comparison uses the actual ordered word normalization. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open MeasureTheory
open ModeProduct (spectrum weight leading)
open CappedModes (envelope)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (g : gaugeDensity β U ≠ 0) (lo : 2 ≤ n) (even : Even n)
    (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (k : ℕ) (hk : Even k)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => fun i => weight (ModeProduct.spectrum (overlap U) i)
local notation "G" => gaugeDensity β U
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (a : ℝ) (ha : 0 < a) (p : a ≤ 1) (hβ : 0 ≤ β)
    (E : Set (Config n))
local notation "Q" => fun A : Config n => CappedModes.density β A (Real.sqrt a) k
local notation "I" => fun (j : ℕ) (A : Config n) => a^(j/2) * ModeProduct.density β A j

def degrees (k : ℕ) := (Finset.range (k+1)).filter Even

theorem member {j : ℕ} : j ∈ degrees k ↔ j ≤ k ∧ Even j := by
  simp [degrees]

def ratio := (∫ A in E, CappedModes.density β A (Real.sqrt a) k ∂law) / Z
def value := a^(k/2) * (∫ A in E, ModeProduct.density β A k ∂law) / Z

theorem integral :
    value β k a E = (∫ A in E, I k A ∂law) / Z := by
  rw [integral_const_mul,value]

theorem integrable (j : ℕ) : IntegrableOn (I j) E law :=
  ((ModeProduct.integrable β j).const_mul _).integrableOn

include ha

theorem nonnegative (j : ℕ) : 0 ≤ I j U :=
  mul_nonneg (pow_nonneg ha.le _) (ModeProduct.nonnegative_density _ _ _)

theorem cost (j : ℕ) (u : Even j) :
    I j U = G * (leading D j * Real.sqrt a ^ j) := by
  dsimp only
  rw [ModeProduct.density,MeasurableMaximum.power a ha u]
  ring

theorem member_bound {j : ℕ} (h : j ∈ degrees k) : I j U ≤ Q U := by
  obtain ⟨v0,b⟩ := (member k).mp h
  rw [cost β U a ha j b]
  exact mul_le_mul_of_nonneg_left (CappedModes.slot D _ k j v0) (gauge_density_nonnegative β U)

include even hk in
theorem sum : Q U ≤ ∑ j ∈ degrees k, I j U := by
  dsimp only
  by_cases y : G = 0
  · rw [CappedModes.density,y,zero_mul]
    exact Finset.sum_nonneg fun j _ => nonnegative β U a ha j
  obtain ⟨j,b,t,e⟩ := maximum β U y even _ (Real.sqrt_pos.mpr ha) k hk
  rw [CappedModes.density,e,← cost β U a ha j t]
  exact Finset.single_le_sum (f:=fun i => I i U)
    (fun i _ => nonnegative β U a ha i) ((member k).mpr ⟨b,t⟩)

include p in
theorem finite : IntegrableOn Q E law :=
  (CappedModes.integrable β _ (Real.sqrt_pos.mpr ha)
    (by simpa using Real.sqrt_le_sqrt p) k).integrableOn

include lo even p

theorem charge {j : ℕ} (h : j ∈ degrees k) :
    value β j a E ≤ ratio β k a E := by
  rw [integral]
  exact div_le_div_of_nonneg_right (integral_mono (integrable β a E j)
    (finite β k a ha p E) (fun A => member_bound β A k a ha h))
    (BareBound.zero_mass β lo even).le

include hk in
theorem cover : ratio β k a E ≤ ∑ j ∈ degrees k, value β j a E := by
  have h (j : ℕ) (_ : j ∈ degrees k) := integrable β a E j
  have t := integral_mono (finite β k a ha p E) (integrable_finsetSum _ h)
    (fun A => sum β A even k hk a ha)
  simp only [integral,← Finset.sum_div]
  rw [integral_finsetSum _ h] at t
  exact div_le_div_of_nonneg_right t (BareBound.zero_mass β lo even).le

end

end
end XuGap.EvenEnvelope
#print axioms XuGap.EvenEnvelope.parity
#print axioms XuGap.EvenEnvelope.below
#print axioms XuGap.EvenEnvelope.even_count
#print axioms XuGap.EvenEnvelope.short
#print axioms XuGap.EvenEnvelope.long
#print axioms XuGap.EvenEnvelope.maximum
#print axioms XuGap.EvenEnvelope.degrees
#print axioms XuGap.EvenEnvelope.member
#print axioms XuGap.EvenEnvelope.ratio
#print axioms XuGap.EvenEnvelope.value
#print axioms XuGap.EvenEnvelope.integral
#print axioms XuGap.EvenEnvelope.integrable
#print axioms XuGap.EvenEnvelope.nonnegative
#print axioms XuGap.EvenEnvelope.cost
#print axioms XuGap.EvenEnvelope.member_bound
#print axioms XuGap.EvenEnvelope.sum
#print axioms XuGap.EvenEnvelope.finite
#print axioms XuGap.EvenEnvelope.charge
#print axioms XuGap.EvenEnvelope.cover
