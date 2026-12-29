import XuGap.OriginalShortCoverSiteCount851
import Mathlib.Analysis.SpecificLimits.Normed
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {I:Type*}[Fintype I]
def originalShortSiteCap851 (ρ:ℝ):ℝ :=
  ∑' n:ℕ, ((2*(n:ℝ)+1)^4)*Real.exp (-ρ*(n:ℝ))
theorem originalShortSiteCap_summable851 (ρ:ℝ)(hρ:0<ρ):
    Summable (fun n:ℕ=>((2*(n:ℝ)+1)^4)*Real.exp (-ρ*(n:ℝ))) :=by
  let q:=Real.exp (-ρ)
  have hq:‖q‖<1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hρ)
  have hs (k:ℕ):Summable (fun n:ℕ=>(n:ℝ)^k*q^n):=
    summable_pow_mul_geometric_of_norm_lt_one k hq
  have hh:=((((hs 4).mul_left 16).add ((hs 3).mul_left 32)).add
    ((hs 2).mul_left 24)).add (((hs 1).mul_left 8).add (hs 0))
  convert hh using 1
  funext n
  rw [show -ρ*(n:ℝ)=(n:ℝ)*(-ρ) by ring,Real.exp_nat_mul]
  dsimp [q]
  ring
/-- Actual four-dimensional shortest cover has a period-uniform
exponential site sum, using exact shell decomposition and positive
summable majorant. -/
theorem originalShortCoverSiteSum851
    (v:I→Fin 4→ℤ)(hv:Function.Injective v)(d:I→ℕ)
    (h:∀ i a, -(d i:ℤ)≤v i a ∧ v i a≤(d i:ℤ))
    (ρ:ℝ)(hρ:0<ρ):
    ∑ i,Real.exp (-ρ*(d i:ℝ))≤originalShortSiteCap851 ρ:=by
  classical
  let S:=Finset.univ.image d
  have hm:Finset.univ.toSet.MapsTo d S.toSet:=fun i _=>Finset.mem_image_of_mem d (Finset.mem_univ i)
  have he:(∑ i,Real.exp (-ρ*(d i:ℝ)))=
      ∑ n∈S, ((Finset.univ.filter (fun i=>d i=n)).card:ℝ)*Real.exp (-ρ*n):=by
    rw [←Finset.sum_fiberwise_of_maps_to hm]
    apply Finset.sum_congr rfl
    intro n hn
    calc
      _=∑ i∈Finset.univ.filter (fun i=>d i=n),Real.exp (-ρ*(n:ℝ)):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _=_:=by simp
  rw [he]
  unfold originalShortSiteCap851
  calc
    _≤∑ n∈S,(2*(n:ℝ)+1)^4*Real.exp (-ρ*(n:ℝ)):=by
      apply Finset.sum_le_sum
      intro n _
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast originalShortCoverSiteCount851 v hv d h n
    _≤_ :=(originalShortSiteCap_summable851 ρ hρ).sum_le_tsum S (fun _ _=>by positivity)
#print axioms originalShortSiteCap_summable851
#print axioms originalShortCoverSiteSum851
end
end XuGap.NativeSchwartz
