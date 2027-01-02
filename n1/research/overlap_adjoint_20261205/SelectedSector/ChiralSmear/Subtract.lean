import ChiralSmear.Spin

/-! A spin pair has dimension three. The two factor weights combine with exactly one volume element. -/
namespace XuGap.ChiralSmear
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 MeasureTheory
open ChiralQuartet (slot unitRow)
variable {n : ℕ} [NeZero n] (U : Config n)
local notation "J" => Site n × Fin 3
local notation "ψ" => FreeAlgebra.ι ℂ (X := Slot n)
local notation "A" => berezin U 0
variable (i j : Site n × Fin 3)
variable (a : ℝ) (ha : 0 < a) (Z : ℝ) (f g : Site n → ℂ)
local notation "c" => ((a ^ (-(3:ℝ) / 2) : ℝ) : ℂ)

theorem linear (x : Site n) (s : Fin 4) (k : Fin 3) :
    polyAt a U x (FreeAlgebra.ι ℂ (Letter.gluino [] s,k)) = c • ψ (slot (x,k) s) := by
  rw [polyAt,FreeAlgebra.lift_ι_apply]
  simp [Letter.weight,factorAt,spinDiffs,row,Matrix.one_apply,slot]

def positiveSpin := chargeSpin * ((1 / 2 : ℂ) • (1 + gradingSpin))

theorem positive_entries :
    positiveSpin = !![0,-1,0,0;1,0,0,0;0,0,0,0;0,0,0,0] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [positiveSpin,OriginalMeasure.charge_entries,gradingSpin,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]
  all_goals first | decide | (split <;> first | ring1 | (rename_i h; exact (h (by decide)).elim))

theorem at_site (x : Site n) :
    polyAt a U x plusRaw = (c*c) • ∑ k : Fin 3, chargePair (x,k) := by
  unfold plusRaw
  change polyAt a U x ((1 / 2 : ℂ) • ∑ s, ∑ t, ∑ k : Fin 3,
    positiveSpin s t • (FreeAlgebra.ι ℂ (Letter.gluino [] s,k) *
      FreeAlgebra.ι ℂ (Letter.gluino [] t,k))) = _
  rw [positive_entries]
  simp only [map_smul,map_sum,map_mul,linear U a]
  simp only [Fin.sum_univ_succ]
  simp [chargePair,Finset.sum_sub_distrib,← Finset.smul_sum,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_sub]
  module

include ha in
theorem physical_power : (a:ℂ)^4 * (c*c) = (a:ℂ) := by
  rw [← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_mul,← Real.rpow_add ha,
    ← Real.rpow_natCast,← Real.rpow_add ha]
  norm_num

def plusSmear (U : Config n) : Obs n :=
  (Z : ℂ) • ∑ x, (a ^ 4 : ℂ) • f x • polyAt a U x plusRaw

include ha in
theorem smear :
    plusSmear a Z f U = ∑ i : J, ((a:ℂ)*Z*f i.1) • chargePair i := by
  rw [plusSmear,Fintype.sum_prod_type (f := fun i : J => ((a:ℂ) * Z * f i.1) • chargePair i),Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [at_site,smul_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [show (Z:ℂ)*((a:ℂ)^4*(f x*(c*c))) = ((a:ℂ)^4*(c*c))*Z*f x by ring,
    physical_power a ha]

end

/-! The physical massless mean is calculated on the original denominator. Subtraction becomes one unit per ordered color pair at each lattice site. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory
open PlusQuartet (joint weight)
variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
local notation "J" => Site r.geometry.n × Fin 3
local notation "β" => r.beta
local notation "λ₀" => gaugeDensity r.beta U
local notation "V" => denominator (n:=r.geometry.n) r.beta 0
local notation "L" => linkMeasure r.geometry.n
local notation "a" => r.spacing
local notation "d" => ChiralQuartet.diagonal U
variable (Z : ℝ) (f g : Site r.geometry.n → ℂ)

def plusA (U : r.gaugeConfig) : Obs r.geometry.n :=
  plusSmear a Z f U - algebraMap ℂ _ (expect β 0 (plusSmear (n:=r.geometry.n) a Z f))

theorem pair_contact (i : J) :
    (λ₀:ℂ) * berezin U 0 (chargePair i) = (λ₀:ℂ) * vacuum U 0 := by
  rw [read_pair]
  exact (ChiralQuartet.pair β U r.geometry.lower r.geometry.even r.beta_nonneg i).trans
    (ChiralQuartet.vacuum_weight β U r.geometry.lower r.geometry.even).symm

theorem weighted_mean :
    (λ₀:ℂ) * berezin U 0 (plusSmear a Z f U) =
    (∑ i : J, (a:ℂ)*Z*f i.1) * ((λ₀:ℂ) * vacuum U 0) := by
  rw [smear U a r.spacing_pos,map_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_left_comm,pair_contact]

theorem mean :
    expect β 0 (plusSmear (n:=r.geometry.n) a Z f) = ∑ i : J, (a:ℂ)*Z*f i.1 := by
  unfold expect
  simp_rw [fun A => weighted_mean r A Z f]
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ _ (actualU2_original_denominator_nonzero r)

theorem subtract :
    plusA r Z f U = ∑ i : J, ((a:ℂ)*Z*f i.1) • (chargePair i - 1) := by
  rw [plusA,mean,smear U a r.spacing_pos,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_sub,Algebra.algebraMap_eq_smul_one]

theorem marked :
    (λ₀:ℂ) * berezin U 0 (plusA r Z f U * plusA r Z g U) =
    ((a:ℂ)*Z)^2 * ∑ i : J, ∑ j : J, f i.1*g j.1 *
      ((λ₀:ℂ) * ChiralQuartet.observed U i j) := by
  rw [subtract,subtract,Finset.sum_mul,map_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,centered,smul_eq_mul,smul_eq_mul]
  ring

theorem disjoint (h : ∀ x, f x * g x = 0) :
    (λ₀:ℂ) * berezin U 0 (plusA r Z f U * plusA r Z g U) =
    ((a:ℂ)*Z)^2 * ∑ i : J, ∑ j : J, f i.1*g j.1 * (joint r U i j:ℂ) := by
  rw [marked]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases e : i = j
  · subst j
    rw [h,zero_mul,zero_mul]
  rw [PlusQuartet.law r U i j e]

end

end
end XuGap.ChiralSmear
#print axioms XuGap.ChiralSmear.linear
#print axioms XuGap.ChiralSmear.positiveSpin
#print axioms XuGap.ChiralSmear.positive_entries
#print axioms XuGap.ChiralSmear.at_site
#print axioms XuGap.ChiralSmear.physical_power
#print axioms XuGap.ChiralSmear.plusSmear
#print axioms XuGap.ChiralSmear.smear
#print axioms XuGap.ChiralSmear.plusA
#print axioms XuGap.ChiralSmear.pair_contact
#print axioms XuGap.ChiralSmear.weighted_mean
#print axioms XuGap.ChiralSmear.mean
#print axioms XuGap.ChiralSmear.subtract
#print axioms XuGap.ChiralSmear.marked
#print axioms XuGap.ChiralSmear.disjoint
