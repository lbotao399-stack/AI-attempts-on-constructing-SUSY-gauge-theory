import LossPlacement

/-!
# A single site action on the original magnetic links, seam included
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
open XuGap.ActualMagneticSignedPaths (Step)
variable [NeZero n]

def moveLinks (g : Site n → SU2) (U : Config n) : Config n :=
  (fun p : Link n => g p.1) * U *
    (fun p => seam (1 : Config n) p * (g (advance p.1 p.2))⁻¹ * (seam (1 : Config n) p)⁻¹)

def atSite (x : Site n) (v : SU2) (z : Site n) := if z = x then v else 1

def spinSite (x : Site n) (v : SU2) := moveLinks (atSite x v)

theorem moveLinks.seamed (g : Site n → SU2) (U : Config n) (x : Site n) (i : Fin 4) :
    seam (moveLinks g U) (x,i) = g x * seam U (x,i) * (g (advance x i))⁻¹ := by
  simp only [moveLinks,seam,Pi.mul_apply,Pi.one_apply,one_mul]
  group

theorem moveLinks.edge (g : Site n → SU2) (U : Config n) (x : Site n) (j : Step) :
    MagneticGrid.carry (seam (moveLinks g U)) x j =
    g x * MagneticGrid.carry (seam U) x j * (g (neighbor x j))⁻¹ := by
  rcases j with ⟨i,q⟩
  cases q <;> simp [MagneticGrid.carry,neighbor,moveLinks.seamed,back_forward,mul_assoc]

theorem moveLinks.path (g : Site n → SU2) (U : Config n) (x : Site n) (p : List Step) :
    pathProduct (moveLinks g U) p x = g x * pathProduct U p x * (g (endSite p x))⁻¹ := by
  induction p generalizing x with
  | nil => simp [pathProduct,endSite]
  | cons j p ih =>
    rw [pathProduct,pathProduct,endSite,edge,ih]
    group

theorem moveLinks.continuous (g : Site n → SU2) : Continuous (moveLinks g) :=
  (continuous_const.mul continuous_id).mul continuous_const

theorem gaugeHaar_right : Measure.IsMulRightInvariant gaugeHaar := by
  constructor
  intro v
  letI : IsProbabilityMeasure (Measure.map (· * v) gaugeHaar) := by
    constructor
    rw [Measure.map_apply (measurable_mul_const v) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  exact XuGap.ActualSU2HaarU01.haar_unique _

omit [NeZero n] in
theorem link_translate (L R : Config n) (f : Config n → ℝ) :
    (∫ U, f (L * U * R) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  letI : Measure.IsMulRightInvariant gaugeHaar := gaugeHaar_right
  unfold linkMeasure
  exact (integral_mul_left_eq_self (fun U => f (U * R)) L).trans (integral_mul_right_eq_self f R)

theorem spinSite.integral (x : Site n) (v : SU2) (f : Config n → ℝ) :
    (∫ U, f (spinSite x v U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  unfold spinSite moveLinks
  exact link_translate _ _ f

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.moveLinks.seamed
#print axioms XuGap.MagneticGrid.Centered.moveLinks.edge
#print axioms XuGap.MagneticGrid.Centered.moveLinks.path
#print axioms XuGap.MagneticGrid.Centered.moveLinks.continuous
#print axioms XuGap.MagneticGrid.Centered.gaugeHaar_right
#print axioms XuGap.MagneticGrid.Centered.link_translate
#print axioms XuGap.MagneticGrid.Centered.spinSite.integral

/-!
# The two orientations of each affected link share one chord price
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
theorem price_pair {v : SU2} (p : traceReal (fundamental v) = 2*c) (q u : SU2) :
    originalNativeBondPrice944 (q*v*u)+originalNativeBondPrice944 (q*v⁻¹*u) =
    2*originalNativeBondPrice944 (q*u) + (1-c)*traceReal (fundamental (q*u)) := by
  have h : fundamental (q*v*u)+fundamental (q*v⁻¹*u) =
      ((2*c:ℝ):ℂ) • fundamental (q*u) := by
    simp only [fund_mul,fund_inv,←Matrix.add_mul,←Matrix.mul_add,fundamental_add_star,
      p,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  have t := congrArg (fun m => (Matrix.trace m).re) h
  simp only [Matrix.trace_add,Matrix.trace_smul,Complex.add_re,smul_eq_mul,Complex.re_ofReal_mul] at t
  unfold originalNativeBondPrice944 traceReal
  linarith only [t]

variable [NeZero n] {x : Site n} {v : SU2}

def headSite (p : Link n) := advance p.1 p.2

def incident (x : Site n) (p : Link n) : ℝ :=
  (if p.1 = x then 1 else 0) + (if headSite p = x then 1 else 0)

theorem incident.total (x : Site n) : ∑ p, incident x p = 8 := by
  have h (p : Site n) (i : Fin 4) : headSite (p,i) = x ↔ p = retreat x i := by
    refine ⟨fun t => ?_,fun t => t.symm ▸ back_forward x i⟩
    rw [←t]; exact (forward_back p i).symm
  rw [Fintype.sum_prod_type,sum_comm]
  norm_num [incident,h,Finset.sum_add_distrib]

theorem no_loop (b : 1 < n) (p : Link n) : headSite p ≠ p.1 := by
  intro e
  have h := congrArg (fun z => coord z p.2) e
  have u : coord (headSite p) p.2 = coord p.1 p.2 + 1 := by
    rcases p with ⟨x,i⟩
    fin_cases i <;> simp [headSite,advance,coord]
  change coord (headSite p) p.2 = coord p.1 p.2 at h
  rw [u] at h
  have ht : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have r := congrArg Fin.val ht
  rw [Fin.val_one',Nat.mod_eq_of_lt b,Fin.val_zero] at r
  contradiction

theorem spinSite.price (b : 1 < n) (p : traceReal (fundamental v) = 2*c) (q : c ≤ 1)
    (U Q : Config n) (x : Site n) (l : Link n) :
    originalNativeBondPrice944 (spinSite x v U l * (Q l)⁻¹) +
    originalNativeBondPrice944 (spinSite x v⁻¹ U l * (Q l)⁻¹) ≤
      2*originalNativeBondPrice944 (U l*(Q l)⁻¹)+ 2*(1-c)*incident x l := by
  have h (a b : SU2) : originalNativeBondPrice944 (a*v*b)+originalNativeBondPrice944 (a*v⁻¹*b) ≤
      2*originalNativeBondPrice944 (a*b) + 2*(1-c) := by
    rw [price_pair p, mul_comm (2:ℝ) (1-c)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (fundamental_trace_le _) (sub_nonneg.mpr q))
  simp only [spinSite,moveLinks,Pi.mul_apply,atSite,incident,show advance l.1 l.2 = headSite l from rfl]
  by_cases s : l.1 = x
  · have t : headSite l ≠ x := s ▸ no_loop b l
    simpa only [if_pos s,if_neg t,inv_one,mul_one,mul_inv_cancel,add_zero,mul_assoc,one_mul,mul_inv_cancel_left] using h 1 (U l*(Q l)⁻¹)
  by_cases t : headSite l = x
  · let a := seam (1 : Config n) l
    have z := h (U l*a) (a⁻¹*(Q l)⁻¹)
    rw [add_comm (originalNativeBondPrice944 (U l * a * v * _))] at z
    simp only [if_pos t,if_neg s,inv_one,inv_inv,one_mul,zero_add,mul_one]
    simpa only [a,mul_assoc,mul_inv_cancel_left] using z
  simp [s,t,two_mul]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.price_pair
#print axioms XuGap.MagneticGrid.Centered.incident.total
#print axioms XuGap.MagneticGrid.Centered.no_loop
#print axioms XuGap.MagneticGrid.Centered.spinSite.price

/-!
# A dimension-independent product inequality for the original noise and every tag
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
variable [NeZero n] {x : Site n} {v : SU2}
def noiseAction (U Q : Config n) :=
  ∑ l : Link n, originalNativeBondPrice944 (U l*(Q l)⁻¹)

theorem spinSite.action (b : 1 < n) (p : traceReal (fundamental v) = 2*c) (q : c ≤ 1)
    (U Q : Config n) (x : Site n) :
    noiseAction (spinSite x v U) Q + noiseAction (spinSite x v⁻¹ U) Q ≤
      2 * noiseAction U Q + 16*(1-c) := by
  have f := sum_le_sum (s:=univ) fun l _ => spinSite.price b p q U Q x l
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,incident.total] at f
  unfold noiseAction
  linarith only [f]

omit [NeZero n] in
theorem noiseAction.exp (U Q : Config n) (y : ℝ) :
    originalNativeBondProduct944 n y Q U = Real.exp (-y * noiseAction U Q) * ceiling y n := by
  have h : Fintype.card (Link n) = 4*n^4 := by simp [Link,Site]; ring
  simp only [originalNativeBondProduct944,originalNativeBondDensity944,originalNativeBondRaw944,
    div_eq_mul_inv,prod_mul_distrib,prod_const,card_univ,h,←Real.exp_sum,
    ←Finset.mul_sum,noiseAction,ceiling]

theorem spinSite.weight (b : 1 < n) (p : traceReal (fundamental v) = 2*c) (q : c ≤ 1)
    (hy : 0 ≤ y) (cost : 8*y*(1-c) ≤ Real.log 2) (U Q : Config n) (x : Site n) :
    originalNativeBondProduct944 n y Q U ^ 2 ≤
      4 * originalNativeBondProduct944 n y Q (spinSite x v U) *
        originalNativeBondProduct944 n y Q (spinSite x v⁻¹ U) := by
  have r : -y * noiseAction U Q + -y * noiseAction U Q ≤
      Real.log 2 + Real.log 2 + (-y * noiseAction (spinSite x v U) Q) +
      -y * noiseAction (spinSite x v⁻¹ U) Q := by
    linarith only [mul_le_mul_of_nonneg_left (spinSite.action b p q U Q x) hy,cost]
  have e := Real.exp_le_exp.mpr r
  simp only [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] at e
  simp only [noiseAction.exp]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (ceiling y n))]

attribute [local instance] Choices.finite
theorem spinSite.mass (b : 1 < n) (p : traceReal (fundamental v) = 2*c) (q : c ≤ 1)
    (d : Draw m n) (cost : 8*d.y*(1-c) ≤ Real.log 2) (U : Config n) (x : Site n)
    (V : Config m) (t : d.P.label) :
    d.mass t V U ^ 2 ≤ 4 * d.mass t V (spinSite x v U) * d.mass t V (spinSite x v⁻¹ U) := by
  unfold Draw.mass
  linarith only [mul_le_mul_of_nonneg_left (spinSite.weight b p q d.hy cost U (d.P.predict V t) x)
    (sq_nonneg (d.P.prob V t))]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.spinSite.action
#print axioms XuGap.MagneticGrid.Centered.noiseAction.exp
#print axioms XuGap.MagneticGrid.Centered.spinSite.weight
#print axioms XuGap.MagneticGrid.Centered.spinSite.mass
