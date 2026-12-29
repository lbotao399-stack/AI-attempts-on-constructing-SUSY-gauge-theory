import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Original Vacuum Energy Lemma6(a): finite Blaschke zero factors
with count q/V bounded; small exponent is controlled by arithmetic
mean of the same shifted square-root singularities. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace XuGap.NativeSchwartz
variable {q:ℕ} [NeZero q]
 (a b:Fin q→ℝ) {α:ℝ}
 (hα:0≤α) (hsmall:α*(q:ℝ)≤1/2)
 (ha:∀ i,0<a i) (hb:∀ i,a i≤b i)

include hα hsmall ha hb in
omit [NeZero q] in
theorem originalU05Blaschke_power851 (i:Fin q):
    a i^(α*(q:ℝ))≤1+(b i)^((1:ℝ)/2):=by
  have hb0:0≤b i:=(ha i).le.trans (hb i)
  have hq:0≤α*(q:ℝ):=by positivity
  by_cases h:a i≤1
  · exact (Real.rpow_le_one (ha i).le h hq).trans (le_add_of_nonneg_right (Real.rpow_nonneg hb0 _))
  · have hbase:1≤a i:=le_of_not_ge h
    exact ((Real.rpow_le_rpow_of_exponent_le hbase hsmall).trans
      (Real.rpow_le_rpow (ha i).le (hb i) (by norm_num))).trans (le_add_of_nonneg_left zero_le_one)

include hα hsmall ha hb in
theorem originalU05Blaschke_amgm851:
    ∏ i:Fin q,a i^α≤1+((q:ℝ)⁻¹)*(∑ i:Fin q,(b i)^((1:ℝ)/2)):=by
  have hq:0<(q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let w:Fin q→ℝ:=fun _=>(q:ℝ)⁻¹
  let z:Fin q→ℝ:=fun i=>a i^(α*(q:ℝ))
  have hw:∑ i:Fin q,w i=1:=by
    simp [w,hq.ne',mul_inv_cancel₀]
  have h:=Real.geom_mean_le_arith_mean_weighted Finset.univ w z
    (fun _ _=>inv_nonneg.mpr hq.le) hw (fun i _=>Real.rpow_nonneg (ha i).le _)
  have hprod:(∏ i:Fin q,z i^w i)=∏ i:Fin q,a i^α:=by
    apply Finset.prod_congr rfl
    intro i _
    dsimp [w,z]
    rw [←Real.rpow_mul (ha i).le]
    congr 1
    field_simp
  rw [hprod] at h
  refine h.trans ?_
  calc
    _≤∑ i:Fin q,w i*(1+(b i)^((1:ℝ)/2)):=Finset.sum_le_sum fun i _=>
      mul_le_mul_of_nonneg_left (originalU05Blaschke_power851 a b hα hsmall ha hb i) (inv_nonneg.mpr hq.le)
    _=_:=by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,hw,w]
      rw [←Finset.mul_sum]

#print axioms XuGap.NativeSchwartz.originalU05Blaschke_power851
#print axioms XuGap.NativeSchwartz.originalU05Blaschke_amgm851
end XuGap.NativeSchwartz
