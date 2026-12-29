import VisibleModes.VisibleBlade

/-! The unscaled centered reading. The actual tilted source on
the same projected rows gives one vacuum and one factor per line. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {J : Type} {n : ℕ} (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) (hu : gaugeDensity s.reference.beta U ≠ 0)
    (hr : 0 < s.rho)
    (X : Matrix (Fin n) s.reference.slots ℂ) (B : Matrix J s.reference.slots ℂ)
local notation "R" => s.reference
local notation "A" => s.reference.spacing


def visible_sum (S : Finset ℝ) := ∑ t ∈ S, atom U t

def visible_read (S : Finset ℝ) :=
  sea_contract (fun ij => ∑ t ∈ S, sea_at U s.mass t (X ij.1) (X ij.2))
    (List.ofFn (id : Fin n → Fin n))

include hu hr in
theorem visible_packet (S : Finset ℝ) (x y : Test s.reference.slots) :
    ((x ᵥ* visible_sum s U S) ᵥ* sea_kernel U s.mass false) ⬝ᵥ
        (y ᵥ* visible_sum s U S) =
      ((1-s.mass:ℝ):ℂ) * ∑ t ∈ S, sea_at U s.mass t x y := by
  have a : (visible_sum s U S) * (visible_sum s U S) = visible_sum s U S := by
    unfold visible_sum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem t ht, (atom_fibre hu t).sq]
    exact fun q _ e => (atom_fibre hu t).disjoint (atom_fibre hu q) (Ne.symm e)
  have b : (visible_sum s U S * sea_covariance U s.mass)ᵀ =
      -(visible_sum s U S * sea_covariance U s.mass) := by
    simp only [visible_sum,sea_covariance,Finset.sum_mul,Matrix.transpose_sum,
      ← Matrix.mul_assoc,sea_at_skew _ U hu (residual_mass_pos s hr) s.mass_le_one,
      Finset.sum_neg_distrib]
  rw [sea_kernel,if_neg (by decide : false ≠ true),row_scale_right,smul_dotProduct,
    smul_eq_mul,Matrix.vecMul_vecMul,project_second (P:=visible_sum s U S) (by rw [← mul_assoc,a]) b x y]
  congr 1
  have e := row_sum_metric S (fun t => x ᵥ* (atom U t * sea_K U s.mass * (-charge))) (conjugated y)
  simp only [rowMetric,conjugated_twice,← row_mul_sum,← Finset.sum_mul, mul_assoc] at e
  simp only [visible_sum,sea_covariance,sea_at,mul_assoc]
  exact e

theorem visible_scalar {ι : Type} (l : List ι) (c : ℂ) (F : ι × ι → ℂ) :
    sea_contract (fun ij => c * F ij) l = c^(l.length / 2) * sea_contract F l := by
  rw [sea_contract,sea_contract,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have d : l.length / 2 = e.2.length := by
    have h := (sea_wicks_degree l e he).2
    omega
  have p (L : List (ι × ι)) :
      (L.map (fun ij => c * F ij)).prod = c^L.length * (L.map F).prod := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ]
      ring
  rw [d,p]
  ring

include hu hr in
theorem visible_exact (S : Finset ℝ) :
    sea_source U s.mass false (blade (X * visible_sum s U S).row) =
      vacuum U s.mass * (((1-s.mass:ℝ):ℂ)^(n/2) * visible_read s U X S) := by
  let f := fun i => X i ᵥ* visible_sum s U S
  have e := sea_wick R (residual_mass_pos s hr) s.mass_le_one U hu false f
    (List.ofFn (id : Fin n → Fin n))
  rw [List.map_ofFn,Function.comp_id,letters_blade] at e
  simp only [f,visible_packet s U hu hr,visible_scalar,List.length_ofFn] at e
  exact e

#print axioms XuGap.visible_sum
#print axioms XuGap.visible_read
#print axioms XuGap.visible_packet
#print axioms XuGap.visible_scalar
#print axioms XuGap.visible_exact
end XuGap
