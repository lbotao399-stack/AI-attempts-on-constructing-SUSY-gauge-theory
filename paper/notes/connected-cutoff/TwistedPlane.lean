import TwistedGram
import FieldReflection
import Paper.Bilinear

/-! # Finite heat positivity for conjugate chiral sources

The exponential contains the plain bilinear. Each of the two physical
fields has had six subtracted, so six is restored before exponentiation.
-/
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Reflect MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+}

def twistedSite (z : ℂ) (x : Lattice N) : Grassmann N :=
  (1/2:ℂ) • (z • plainBilinear x true + star z • plainBilinear x false)

def twistedSites (N : ℕ+) : Finset (Lattice N) :=
  Finset.univ.filter fun x : Lattice N => (x 3).val < N.val/2

def twistedHalf (N : ℕ+) (z : ℂ) : Grassmann N :=
  grassExp (∑ x ∈ twistedSites N, twistedSite z x)

private theorem twisted_spin_form (A : Matrix (Fin 4) (Fin 4) ℂ) :
    form (onSpin (N:=N) A) =
      (1/2:ℂ) • ∑ x : Lattice N, ∑ s, ∑ t, ∑ a : Fin 3,
        A s t • (gluino (x,s,a) * gluino (x,t,a)) := by
  unfold form
  congr 1
  simp only [Component, Fintype.sum_prod_type, onSpin, of_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_smul, zero_smul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem twisted_form (N : ℕ+) (z : ℂ) :
    form (onSpin chargeConj * twistedPhase N z) = ∑ x : Lattice N, twistedSite z x := by
  let D := diagonal fun s : Fin 4 => if s.val < 2 then z else star z
  have ht : twistedPhase N z = onSpin D := by
    ext ⟨x,i,a⟩ ⟨y,j,b⟩
    by_cases hx : x = y <;> by_cases hi : i = j <;> by_cases ha : a = b <;>
      simp [twistedPhase, D, onSpin, Matrix.one_apply, hx, hi, ha]
  have hd : D = z • ((1/2:ℂ) • (1 + (1:ℂ) • gammaFive)) +
      star z • ((1/2:ℂ) • (1 + (-1:ℂ) • gammaFive)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, gammaFive] <;> ring
  rw [ht, spin_mul, twisted_spin_form, hd, mul_add, mul_smul_comm z, mul_smul_comm (star z),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [twistedSite, plainBilinear, ite_true, Bool.false_eq_true, ite_false,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

private theorem twisted_central (s : Finset (Lattice N)) (z : ℂ) :
    (∑ x ∈ s, twistedSite z x) ∈ Central (Component N) := by
  have hn (r : Component N) : subst (-1 : FieldOp N) (gluino r) = -gluino r := by
    change subst _ (gen r) = -gen r
    rw [subst_gen]
    simp [Matrix.one_apply]
  apply central_of_even
  simp only [twistedSite, plainBilinear, map_sum, map_smul, map_add, map_mul, hn, neg_mul_neg]

private theorem twisted_body (s : Finset (Lattice N)) (z : ℂ) :
    body (∑ x ∈ s, twistedSite z x) = 0 := by
  have hg (p : Component N) : body (gluino p) = 0 := body_gen p
  simp [twistedSite, plainBilinear, hg]

theorem twisted_gaussian_split (N : ℕ+) (z : ℂ) :
    gaussianOn (onSpin chargeConj * twistedPhase N z) =
      grassExp (∑ x ∈ (twistedSites N)ᶜ, twistedSite z x) * twistedHalf N z := by
  change grassExp (form _) = _
  unfold twistedHalf
  rw [twisted_form, ← Finset.sum_compl_add_sum (twistedSites N) (twistedSite z),
    Paper.exp_add (twisted_central _ _) (twisted_central _ _) (twisted_body _ _) (twisted_body _ _)]

private theorem plain_restore (x : Lattice N) (b : Bool) :
    plainBilinear x b =
      latticeField x (1 : GaugeField (N*2)) (.bilinear b) + (6:ℕ) • (1 : Grassmann N) := by
  change _ = plainBilinear x b - (6:ℕ) • 1 + (6:ℕ) • 1
  rw [sub_add_cancel]

private theorem theta_plain (cut x : Lattice N) (b : Bool) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N) (plainBilinear x b)) =
      rawSource (physicalJ N) (physicalJ_skew N) (plainBilinear (coarseMirror x) (!b)) := by
  have h6 : theta (reflectionUnit cut) ((6:ℕ) • (1 : FC (Component N))) =
      (6:ℕ) • (1 : FC (Component N)) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, theta_smul, theta_one]
    simp
  simp only [plain_restore, map_add, map_nsmul, map_one, theta_add, h6,
    physical_theta_bilinear cut x 1 1 b]

private theorem theta_twistedSite (cut : Lattice N) (z : ℂ) (x : Lattice N) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N) (twistedSite z x)) =
      rawSource (physicalJ N) (physicalJ_skew N) (twistedSite z (coarseMirror x)) := by
  simp only [twistedSite, map_smul, map_add, theta_smul, theta_add, theta_plain, star_star]
  rw [show star (1/2:ℂ) = 1/2 by norm_num, add_comm]
  rfl

theorem twistedHalf_sector (N : ℕ+) (z : ℂ) :
    Sector (timeSide N) false (rawSource (physicalJ N) (physicalJ_skew N) (twistedHalf N z)) := by
  have h (x : Lattice N) (hx : x ∈ twistedSites N) (b : Bool) :
      Sector (timeSide N) false (rawSource (physicalJ N) (physicalJ_skew N) (plainBilinear x b)) := by
    rw [plain_restore, map_add, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul ℂ]
    exact (raw_latticeField_sector x (Finset.mem_filter.mp hx).2 1 (.bilinear b)).add
      (Sector.one.scale _)
  let A := rawSource (physicalJ N) (physicalJ_skew N) (∑ x ∈ twistedSites N, twistedSite z x)
  have hA : Sector (timeSide N) false A := by
    unfold A
    rw [map_sum]
    refine Sector.sumS _ _ fun x hx => ?_
    rw [twistedSite, map_smul, map_add, map_smul, map_smul]
    exact (((h x hx true).scale _).add ((h x hx false).scale _)).scale _
  have hp (i : ℕ) : Sector (timeSide N) false (A^i) := by
    induction i with
    | zero => rw [pow_zero]; exact Sector.one
    | succ i ih => rw [pow_succ]; exact ih.mul hA
  rw [twistedHalf, grassExp, map_sum]
  refine Sector.sumS _ _ fun i _ => ?_
  rw [map_smul, map_pow]
  exact (hp i).scale _

theorem theta_twistedHalf (cut : Lattice N) (hN : Even N.val) (z : ℂ) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N) (twistedHalf N z)) =
      rawSource (physicalJ N) (physicalJ_skew N)
        (grassExp (∑ x ∈ (twistedSites N)ᶜ, twistedSite z x)) := by
  let A := rawSource (physicalJ N) (physicalJ_skew N) (∑ x ∈ twistedSites N, twistedSite z x)
  let B := rawSource (physicalJ N) (physicalJ_skew N) (∑ x ∈ (twistedSites N)ᶜ, twistedSite z x)
  have he : theta (reflectionUnit cut) A = B := by
    have hf : Function.Involutive (coarseMirror (N:=N)) := coarseMirror_twice
    have hm (x : Lattice N) : x ∈ twistedSites N ↔ coarseMirror x ∈ (twistedSites N)ᶜ := by
      simp only [twistedSites, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, coarseMirror_val]
      obtain ⟨n,hn⟩ := hN
      have hx := ZMod.val_lt (x 3)
      omega
    unfold A B
    rw [map_sum, theta_sum, map_sum]
    exact Finset.sum_bijective coarseMirror hf.bijective hm (fun x _ => theta_twistedSite cut z x)
  have hp (i : ℕ) : theta (reflectionUnit cut) (A^i) = B^i := by
    induction i with
    | zero => rw [pow_zero, pow_zero, theta_one]
    | succ i ih => rw [pow_succ, pow_succ, theta_mul, ih, he]
  rw [twistedHalf, grassExp, grassExp, map_sum, theta_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_pow, theta_smul, map_smul, map_pow]
  change star ((i.factorial:ℂ)⁻¹) • theta (reflectionUnit cut) (A^i) =
    (i.factorial:ℂ)⁻¹ • B^i
  rw [hp]
  simp

theorem twisted_gaussian_pair (cut : Lattice N) (hN : Even N.val) (z : ℂ) :
    rawSource (physicalJ N) (physicalJ_skew N) (gaussianOn (onSpin chargeConj * twistedPhase N z)) =
      theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N) (twistedHalf N z)) *
        rawSource (physicalJ N) (physicalJ_skew N) (twistedHalf N z) := by
  rw [twisted_gaussian_split, map_mul, theta_twistedHalf cut hN]

theorem twisted_thermal_nonneg (cut : Lattice N) (hN : Even N.val) (z : ℂ)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ ∫ U, (reflectedWeight β w cut u k U : ℂ) *
      thermalReading cut U u (gaussianOn (onSpin chargeConj * twistedPhase N z)) ∂gaugeMeasure (N*2) := by
  let F : CBox (GaugeField (N*2)) (Component N) :=
    BoundedContinuousFunction.mkOfCompact ⟨fun _ =>
      rawSource (physicalJ N) (physicalJ_skew N) (twistedHalf N z), continuous_const⟩
  refine thermal_paired_nonneg cut β hw hN (b:=false)
    (fun _ => gaussianOn (onSpin chargeConj * twistedPhase N z)) continuous_const
    (fun _ => F) (fun _ _ => twistedHalf_sector N z) ?_ u hu k (physical_crossing_faced cut hN)
  intro G X Y
  rw [show chord false = 1 from rfl, one_smul]
  exact twisted_gaussian_pair cut hN z

theorem twisted_heat_nonneg (cut : Lattice N) (hN : Even N.val) (z : ℂ)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) :
    let u := 8 * Real.log (N.val:ℝ)^2
    let k := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw cut u k (weightLaw (wilsonFamily N β hw))
    0 ≤ heatMoment cut μ (fun _ => gaussianOn (onSpin chargeConj * twistedPhase N z)) /
      heatMoment cut μ (fun _ => 1) := by
  dsimp only
  rw [← transferMoment_quotient cut β hw hN]
  have h : 0 ≤ transferMoment cut β w
      (fun _ => gaussianOn (onSpin chargeConj * twistedPhase N z)) :=
    twisted_thermal_nonneg cut hN z β hw (8 * Real.log (N.val:ℝ)^2) (by positivity) _
  exact div_nonneg h (transferMoment_vacuum cut β hw hN).le

end
end Paper.Reflection
