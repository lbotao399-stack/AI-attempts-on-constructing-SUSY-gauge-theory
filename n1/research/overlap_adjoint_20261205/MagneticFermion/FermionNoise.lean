import BareChain
import XuGap.OriginalNativeBondTagsMeas944
import XuGap.OriginalNativeEligibleTags944
import XuGap.ActualU1GaugeAdmissionU01
import MeshColumn
import FermionEstimates
import MeshMass

/-!
# Exact upper and lower densities at held links for a shared physical tag
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot SU2 Link linkMeasure)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
open Filter Topology MeasureTheory
variable {n m k : ℕ} {y : ℝ}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure Choices (n m : ℕ) where
  label : Type
  finite : Fintype label
  prob : Config n → label → ℝ
  predict : Config n → label → Config m
  pos : ∀ U t, 0 ≤ prob U t
  unit : ∀ U, ∑ t, prob U t = 1
  weight_meas : ∀ t, Measurable fun U => prob U t
  link_meas : ∀ t i, Measurable fun U => predict U t i

attribute [local instance] Choices.finite

def Choices.bond (P : Choices n m) (hy : 0 ≤ y) : Bond n m :=
  ⟨originalNativeBondWithTags944 y P.prob P.predict,
    originalNativeBondWithTagsMeasurable944 y P.prob P.predict P.weight_meas P.link_meas,
    originalNativeBondWithTagsPositive944 y hy P.prob P.predict P.pos,
    originalNativeBondWithTagsUnit944 y hy P.prob P.predict P.unit⟩

def eligible {α : Type} [Fintype α] (good : Config n → α → Prop)
    [∀ U t, Decidable (good U t)] (h : ∀ t, MeasurableSet {U | good U t})
    (a : ∀ U, ∃ t, good U t) (Q : Config n → α → Config m)
    (b : ∀ t i, Measurable fun U => Q U t i) : Choices n m :=
  ⟨α,inferInstance,originalEligibleWeight944 good,Q,originalEligibleWeightNonneg944 good,
    fun U => originalEligibleWeightUnit944 good U (a U),originalEligibleWeightMeasurable944 good h,b⟩

def ceiling (y : ℝ) (m : ℕ) := (originalNativeBondZ944 y)⁻¹ ^ (4*m^4)
def fraction (y : ℝ) (m : ℕ) := Real.exp (-(8*y*(m:ℝ)^4))

theorem ceiling_pos (hy : 0 ≤ y) (m : ℕ) : 0 < ceiling y m :=
  pow_pos (inv_pos.mpr (originalNativeBondZPositive944 _ hy)) _

theorem fraction_pos (y : ℝ) (m : ℕ) : 0 < fraction y m := Real.exp_pos _

theorem noise_range (hy : 0 ≤ y) (q u : SU2) :
    Real.exp (-(2*y)) * (originalNativeBondZ944 y)⁻¹ ≤ originalNativeBondDensity944 y q u ∧
    originalNativeBondDensity944 y q u ≤ (originalNativeBondZ944 y)⁻¹ := by
  have p : 0 ≤ originalNativeBondPrice944 (u*q⁻¹) := by
    unfold originalNativeBondPrice944
    linarith only [fundamental_trace_le (u*q⁻¹)]
  have c := originalNativeBondPriceUpper944 (u*q⁻¹)
  have t := (inv_pos.mpr (originalNativeBondZPositive944 _ hy)).le
  rw [originalNativeBondDensity944,originalNativeBondRaw944,div_eq_mul_inv]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left c hy])) t,
    mul_le_of_le_one_left t (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) p))⟩

theorem product_range (hy : 0 ≤ y) (Q V : Config m) :
    fraction y m * ceiling y m ≤ originalNativeBondProduct944 m y Q V ∧
    originalNativeBondProduct944 m y Q V ≤ ceiling y m := by
  have a : Fintype.card (Link m) = 4*m^4 := by simp [Link,Site]; ring
  have c : 0 ≤ (originalNativeBondZ944 y)⁻¹ := (inv_pos.mpr (originalNativeBondZPositive944 _ hy)).le
  have t : fraction y m = (Real.exp (-(2*y)))^(4*m^4) := by
    rw [fraction,←Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [t,ceiling,←mul_pow,←a,←card_univ,←prod_const,←prod_const]
  constructor
  · exact prod_le_prod (fun _ _ => mul_nonneg (Real.exp_pos _).le c)
      (fun i _ => (noise_range hy (Q i) (V i)).1)
  exact prod_le_prod (fun i _ => (originalNativeBondDensityPositive944 y hy (Q i) (V i)).le)
    (fun i _ => (noise_range hy (Q i) (V i)).2)

theorem Choices.range (P : Choices n m) (hy : 0 ≤ y) (U : Config n) (V : Config m) :
    fraction y m * ceiling y m ≤ (P.bond hy).read U V ∧
    (P.bond hy).read U V ≤ ceiling y m := by
  have a (r : ℝ) : ∑ t, P.prob U t * r = r := by rw [←sum_mul,P.unit,one_mul]
  constructor
  · refine (a _).symm.le.trans (sum_le_sum fun t _ => ?_)
    exact mul_le_mul_of_nonneg_left (product_range hy (P.predict U t) V).1 (P.pos U t)
  refine le_trans (sum_le_sum fun t _ => ?_) (a _).le
  exact mul_le_mul_of_nonneg_left (product_range hy (P.predict U t) V).2 (P.pos U t)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.ceiling_pos
#print axioms XuGap.MagneticGrid.Centered.fraction_pos
#print axioms XuGap.MagneticGrid.Centered.noise_range
#print axioms XuGap.MagneticGrid.Centered.product_range
#print axioms XuGap.MagneticGrid.Centered.Choices.range

/-!
# One held value controls the original undivided ratio with sharp oscillation cost
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot SU2 Link linkMeasure)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
open Filter Topology MeasureTheory
variable {n m k : ℕ} {y : ℝ}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable (P : Choices n m) (hy : 0 ≤ y)
variable {f : Config n → ℝ}

theorem Choices.held_int (hf : Integrable f (linkMeasure n)) (V : Config m) :
    Integrable (fun U => f U * (P.bond hy).read U V) (linkMeasure n) := by
  have mv : Measurable (fun U => (P.bond hy).read U V) :=
    (P.bond hy).meas.comp (measurable_id.prodMk measurable_const)
  refine (hf.norm.mul_const (ceiling y m)).mono'
    (hf.aestronglyMeasurable.mul mv.aestronglyMeasurable) (Eventually.of_forall fun U => ?_)
  rw [norm_mul,Real.norm_eq_abs ((P.bond hy).read _ _),abs_of_nonneg ((P.bond hy).pos _ _)]
  exact mul_le_mul_of_nonneg_left (P.range hy U V).2 (norm_nonneg _)

theorem Choices.held (hf : Integrable f (linkMeasure n)) (p : ∀ U, 0 ≤ f U) (V : Config m) :
    (∫ U, f U ∂linkMeasure n) * (fraction y m * ceiling y m) ≤ (P.bond hy).out f V ∧
    (P.bond hy).out f V ≤ (∫ U, f U ∂linkMeasure n) * ceiling y m := by
  rw [←integral_mul_const,←integral_mul_const]
  exact ⟨integral_mono (hf.mul_const _) (P.held_int hy hf V)
      (fun U => mul_le_mul_of_nonneg_left (P.range hy U V).1 (p U)),
    integral_mono (P.held_int hy hf V) (hf.mul_const _)
      (fun U => mul_le_mul_of_nonneg_left (P.range hy U V).2 (p U))⟩

variable {S : MagneticScales} {b : Micro S}
variable (P : Choices n S.n) (T : Chain b.side n)

theorem last_range (x : Column b) (V : Config S.n) :
    x.compensated * (fraction y S.n * ceiling y S.n) ≤ atTerminal (T.step (P.bond hy)) x V ∧
    atTerminal (T.step (P.bond hy)) x V ≤ x.compensated * ceiling y S.n := by
  obtain ⟨_,a,h⟩ := chain_integral T x.density (density_meas x) (density_integrable x)
  have c := P.held hy a (chain_positive _ _ (density_nonneg x)) V
  rw [h] at c
  simp only [atTerminal,Chain.out,Column.compensated,Column.integral,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left c.1 (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_left c.2 (Real.exp_pos _).le⟩

theorem last_positive (x : Column b) (h : 0 < x.integral) (V : Config S.n) :
    0 < atTerminal (T.step (P.bond hy)) x V :=
  (mul_pos (mul_pos (Real.exp_pos _) h) (mul_pos (fraction_pos _ _) (ceiling_pos hy _))).trans_le
    (last_range hy P T x V).1

theorem last_relative (x : Column b) (h : 0 < b.vac.integral) (V : Config S.n)
    {c : ℝ} (p : 0 ≤ c)
    (a : c * atTerminal (T.step (P.bond hy)) b.vac V ≤ atTerminal (T.step (P.bond hy)) x V) :
    fraction y S.n * c ≤ x.compensated / b.vac.compensated := by
  apply (le_div_iff₀ (show 0 < b.vac.compensated from mul_pos (Real.exp_pos _) h)).mpr
  apply le_of_mul_le_mul_right _ (ceiling_pos hy S.n)
  rw [show fraction y S.n * c * b.vac.compensated * ceiling y S.n =
    c * (b.vac.compensated * (fraction y S.n * ceiling y S.n)) by ring]
  exact (mul_le_mul_of_nonneg_left (last_range hy P T b.vac V).1 p).trans
    (a.trans (last_range hy P T x V).2)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Choices.held_int
#print axioms XuGap.MagneticGrid.Centered.Choices.held
#print axioms XuGap.MagneticGrid.Centered.last_range
#print axioms XuGap.MagneticGrid.Centered.last_positive
#print axioms XuGap.MagneticGrid.Centered.last_relative

/-!
# One point at the last noise level replaces two absolute bounds and a patch integral
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Filter Topology MeasureTheory Submodule
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}


def singleFloor (S : MagneticScales) (m : ℕ) (y : ℝ) :=
  28 * fraction y S.n * S.h⁻¹^4 * (m:ℝ)^8

theorem single_positive (S : MagneticScales) (m : ℕ) [NeZero m] (y : ℝ) :
    0 < singleFloor S m y :=
  mul_pos (mul_pos (mul_pos (by norm_num) (fraction_pos _ _)) (pow_pos (inv_pos.mpr S.hh) 4))
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos m)) 8)

theorem single_scaling (S : MagneticScales) (m : ℕ) [NeZero m] (y : ℝ) :
    singleFloor S m y * cellVolume S m ^ 2 = fraction y S.n * (28*(S.n:ℝ)^8*S.weight) := by
  have k : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  unfold singleFloor cellVolume MagneticScales.period MagneticScales.weight
  have cancel : (m:ℝ)^8 * (m:ℝ)⁻¹^8 = 1 := by
    rw [←mul_pow, mul_inv_cancel₀ k, one_pow]
  conv_rhs => rw [←one_mul (fraction y S.n), ←cancel]
  ring

variable {y : ℝ} (hy : 0 ≤ y) (P : Choices n S.n) (z : Chain b.side n)

omit [NeZero n] in
theorem held_paid {vac mark : State S.n} {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
    (g : StableMesh (σ:=σ) v a i j) (c : commonChart h side v a i j q vac mark)
    (unmarked₀ : (⟪plusKet S.n,vac⟫_ℂ).re = atTerminal (z.step (P.bond hy)) b.vac U)
    (marked₀ : (⟪plusKet S.n,mark⟫_ℂ).re =
      atTerminal (z.step (P.bond hy)) (b.meshColumn a i j) U)
    (good : 0 < b.vac.integral) (parity : Even b.side) :
    singleFloor S m y ≤ (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  have u := chart_ratio g c
  rw [unmarked₀,marked₀] at u
  rw [mesh_physical_read a i j parity,Complex.ofReal_re,Complex.ofReal_im]
  rw [le_div_iff₀ (pow_pos (cell_mass_pos S m) 2),single_scaling,←mesh_quotient b a i j]
  have p := S.weight_pos
  exact ⟨last_relative hy P z _ good U (by positivity) u,rfl⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.single_positive
#print axioms XuGap.MagneticGrid.Centered.single_scaling
#print axioms XuGap.MagneticGrid.Centered.held_paid
