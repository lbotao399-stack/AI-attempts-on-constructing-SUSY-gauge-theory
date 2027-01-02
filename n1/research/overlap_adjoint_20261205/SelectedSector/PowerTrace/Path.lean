import PowerTrace.Integral

/-! Only unrestricted positions pay the norm of the corrected transform. Positions retain their original order and the bound uses the original massless normalization. -/
namespace XuGap.PowerTrace
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (j : ℕ)
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v j
local notation "err" => fun A : Config n => remainder β A m v j
open Matrix
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
variable (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → length (q.rows U i) ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "C" => (5/4:ℝ)^j * Real.sqrt (Real.sqrt 2 / m)
local notation "costs" => fun i => (ite (i ∈ s) C 1) * B i
local notation "bound" => (C)^s.card * ∏ i, B i
local notation "pay" => Z masslessTuning + ∫ A, err A ∂law

omit [NeZero n] in
theorem price : (∏ i, costs i) = bound := by
  rw [Finset.prod_mul_distrib,← Finset.prod_filter]
  simp

include b e in
theorem price_pos : 0 ≤ bound := by
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
  by_cases t : i ∈ s
  · exact (OrderedBound.positive _).trans (b (identityConfig n) i t)
  obtain ⟨f,_,c⟩ := e (identityConfig n) i t
  exact (mul_nonneg (by positivity) (OrderedBound.positive _)).trans c

include b e hm u hv h twice

theorem point : ‖W U‖ ≤ w U * bound := by
  change ‖W U‖ ≤ density β U m v j * bound
  rw [BlockNoise.word,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (gauge_density_nonnegative β U),density,mul_assoc]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  refine mul_le_mul_of_nonneg_left
    ((word β U z m hm u v hv h twice j lo even (q.rows U)).trans ?_)
    (gauge_density_nonnegative β U)
  rw [← price β m j lo even a ha hβ q B s]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => OrderedBound.positive _)
    (fun i _ => ?_)) (positive β U z m hm u v hv h j lo even).le
  by_cases d : i ∈ s
  · rw [if_pos d]
    exact (raw β U z m hm u v hv h twice j _).trans
      (mul_le_mul_of_nonneg_left (b U i d) (by positivity))
  obtain ⟨f,t,c⟩ := e U i d
  rw [if_neg d,one_mul,t]
  exact (equation β U z m hm u v hv h twice j a ha.le f).trans c

include r

theorem absolute : (∫ U, ‖W U‖ ∂law) ≤ pay * bound := by
  have i := BlockNoise.request_integrable lo even a ha β hβ q r
  have z := density_int β m hm u v hv h twice j lo even
  have d := integral_mono i.norm (z.mul_const _)
    (fun U => point β U m hm u v hv h twice j lo even a ha hβ q B s b e)
  rw [integral_mul_const] at d
  exact d.trans (mul_le_mul_of_nonneg_right
    (sub_le_iff_le_add'.mp (integral β m hm u v hv h twice j lo even).2)
    (price_pos β m j lo even a ha hβ q B s b e))

theorem normalized :
    ‖actualU1SourceFunctional _ q‖ ≤ pay * bound / Z masslessTuning := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ U, W U ∂law) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (absolute β m hm u v hv h twice j lo even a ha hβ q r B s b e)) hn.le

end

/-! Integrate over a complete history at the first crossing. The denominator is the original massless partition at this finite cutoff. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (j : ℕ)
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v j
local notation "err" => fun A : Config n => remainder β A m v j
open Matrix
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
variable (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → length (q.rows U i) ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "C" => (5/4:ℝ)^j * Real.sqrt (Real.sqrt 2 / m)
local notation "costs" => fun i => (ite (i ∈ s) C 1) * B i
local notation "bound" => (C)^s.card * ∏ i, B i
local notation "pay" => Z masslessTuning + ∫ A, err A ∂law
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include hm u hv h twice lo even L hE forced in
theorem error_crossing :
    (∫ x in E, ρ x.1 x.2 * err x.1 ∂joint) ≤
      Real.exp (-t) * ∫ A, err A ∂law := by
  haveI := BlockNoise.finite n
  exact PathMaximum.weighted L E hE forced (error_int β m hm u v hv h twice j lo even)
    (fun A => (dominated β A m hm u v hv h twice j lo even).1)

include b e r hm u hv h twice L hE forced in
theorem crossing :
    (∫ x in E, ‖ρ x.1 x.2 • W x.1‖ ∂joint) / Z masslessTuning ≤
      Real.exp (-t) * (pay * bound) / Z masslessTuning := by
  haveI := BlockNoise.finite n
  have z := BareBound.zero_mass β lo even
  have i := (BlockNoise.request_integrable lo even a ha β hβ q r).norm
  refine div_le_div_of_nonneg_right (le_trans ?_
    (mul_le_mul_of_nonneg_left (absolute β m hm u v hv h twice j lo even a ha hβ q r B s b e)
      (Real.exp_pos (-t)).le)) z.le
  refine le_trans (le_of_eq ?_) (PathMaximum.weighted L E hE forced i
    (fun _ => norm_nonneg _))
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (L.positive _ _)]))

include b e r hm u hv h twice L hE forced in
theorem restricted :
    ‖(∫ x in E, ρ x.1 x.2 • W x.1 ∂joint) /
      denominator (n:=n) β masslessTuning‖ ≤
      Real.exp (-t) * (pay * bound) / Z masslessTuning := by
  have z := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg z.le]
  exact (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) z.le).trans
    (crossing β m hm u v hv h twice j lo even a ha hβ q r B s b e L E hE forced)

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.price
#print axioms XuGap.PowerTrace.price_pos
#print axioms XuGap.PowerTrace.point
#print axioms XuGap.PowerTrace.absolute
#print axioms XuGap.PowerTrace.normalized
#print axioms XuGap.PowerTrace.error_crossing
#print axioms XuGap.PowerTrace.crossing
#print axioms XuGap.PowerTrace.restricted
