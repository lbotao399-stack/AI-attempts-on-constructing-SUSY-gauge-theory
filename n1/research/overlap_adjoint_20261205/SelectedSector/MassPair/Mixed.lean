import MassPair.Borel

/-! The integrated comparison exceeds the literal massless partition by at most a truncated fourth-order error, for every finite side and coupling. -/
namespace XuGap.MassPair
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
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v
local notation "err" => fun A : Config n => density β A m v * remainder A m

include hm u hv h twice lo even

theorem density_int : Integrable w law := by
  refine (BlockNoise.vacuum_int β m).mono' (density_borel β m v).aestronglyMeasurable
    (Eventually.of_forall (fun A => ?_))
  rw [Real.norm_of_nonneg (nonnegative β A m hm u v hv h twice lo even)]
  exact (bracket β A m hm u v hv h twice lo even).2

theorem error_int : Integrable err law := by
  refine (BlockNoise.vacuum_int β m).mono' ((density_borel β m v).mul
    (remainder_borel m)).aestronglyMeasurable (Eventually.of_forall (fun A => ?_))
  have a := dominated β A m hm u v hv h twice lo even
  rw [Real.norm_of_nonneg a.1]
  exact a.2

theorem lower : Z masslessTuning ≤ ∫ A, w A ∂law := by
  have a := integral_mono (BlockNoise.vacuum_int β masslessTuning)
    (density_int β m hm u v hv h twice lo even)
    (fun A => (bracket β A m hm u v hv h twice lo even).1)
  rwa [BlockNoise.vacuum_total] at a

theorem upper_massive : (∫ A, w A ∂law) ≤ Z m := by
  have a := integral_mono (density_int β m hm u v hv h twice lo even)
    (BlockNoise.vacuum_int β m)
    (fun A => (bracket β A m hm u v hv h twice lo even).2)
  rwa [BlockNoise.vacuum_total] at a

theorem difference :
    (∫ A, w A ∂law) - Z masslessTuning ≤ ∫ A, err A ∂law := by
  have i := density_int β m hm u v hv h twice lo even
  have j := BlockNoise.vacuum_int (n:=n) β masslessTuning
  have d := integral_mono (i.sub j) (error_int β m hm u v hv h twice lo even)
    (fun A => control β A m hm u v hv h twice lo even)
  change (∫ A, w A - V masslessTuning A ∂law) ≤ _ at d
  rwa [integral_sub i j,BlockNoise.vacuum_total] at d

theorem comparison_bound :
    (∫ A, w A ∂law) ≤ Z masslessTuning + ∫ A, err A ∂law :=
  sub_le_iff_le_add'.mp (difference β m hm u v hv h twice lo even)

end

/-! Keep all original ordered positions. Only unrestricted rows pay an inverse square root, and one reweighted vacuum controls the entire integrand. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v
local notation "err" => fun A : Config n => density β A m v * remainder A m
open Matrix
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
local notation "W" => BlockNoise.word lo even a ha β hβ q
variable (s : Finset (Fin q.degree))
    (b : ∀ U j, j ∈ s → length (q.rows U j) ≤ B j)
    (e : ∀ U j, j ∉ s → ∃ f : Slot n → ℂ,
      q.rows U j = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B j)
local notation "costs" => fun j => (ite (j ∈ s) (Real.sqrt (Real.sqrt 2 / m)) 1) * B j
local notation "bound" => (Real.sqrt (Real.sqrt 2 / m))^s.card * ∏ j, B j

omit [NeZero n] in
theorem price : (∏ j, costs j) = bound := by
  rw [Finset.prod_mul_distrib,← Finset.prod_filter]
  simp [div_pow]

include b e in
theorem price_pos : 0 ≤ bound := by
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_)
  by_cases t : j ∈ s
  · exact (OrderedBound.positive _).trans (b (identityConfig n) j t)
  obtain ⟨f,_,c⟩ := e (identityConfig n) j t
  exact (mul_nonneg (by positivity) (OrderedBound.positive _)).trans c

include b e hm u hv h twice in
theorem point :
    ‖W U‖ ≤ w U * bound := by
  change ‖W U‖ ≤ density β U m v * bound
  rw [BlockNoise.word,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (gauge_density_nonnegative β U),density,mul_assoc]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  refine mul_le_mul_of_nonneg_left
    ((word β U z m hm u v hv h twice lo even (q.rows U)).trans ?_)
    (gauge_density_nonnegative β U)
  rw [← price β m lo even a ha hβ q B s]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => OrderedBound.positive _)
    (fun j _ => ?_)) (positive β U z m hm u v hv h lo even).le
  by_cases d : j ∈ s
  · rw [if_pos d]
    exact (raw β U z m hm u v hv h twice _).trans
      (mul_le_mul_of_nonneg_left (b U j d) (Real.sqrt_nonneg _))
  obtain ⟨f,t,c⟩ := e U j d
  rw [if_neg d,one_mul,t]
  exact (equation β U z m hm u v hv h twice a ha.le f).trans c

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.density_int
#print axioms XuGap.MassPair.error_int
#print axioms XuGap.MassPair.lower
#print axioms XuGap.MassPair.upper_massive
#print axioms XuGap.MassPair.difference
#print axioms XuGap.MassPair.comparison_bound
#print axioms XuGap.MassPair.price
#print axioms XuGap.MassPair.price_pos
#print axioms XuGap.MassPair.point
