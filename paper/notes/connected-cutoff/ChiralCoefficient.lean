import ChiralAxial
import Mathlib.Data.List.Sublists

/-! The leading axial coefficients and a product bound from single colour pairs.
The minimal axial degree need not be the actual vanishing order. -/
namespace Paper.Occupied
open Polynomial
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

def chiralSites (N : ℕ+) (b : Bool) : List ((Lattice N × Bool) × Fin 3) :=
  (Finset.univ.filter fun p : (Lattice N × Bool) × Fin 3 => p.1.2 = b).toList

def chiralBase (N : ℕ+) (b : Bool) (p : (Lattice N × Bool) × Fin 3) : ℝ :=
  if p.1.2 = b then 0 else 1

private def chiralPolynomial (s : (Lattice N × Bool) × Fin 3 → ℝ) :
    List ((Lattice N × Bool) × Fin 3) → List ((Lattice N × Bool) × Fin 3) → Polynomial ℝ
  | [],v => C (chiralMass cut U s v)
  | p::w,v => chiralPolynomial s w v + X^2 * chiralPolynomial s w (p::v)

private theorem chiralPolynomial_eval (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (w v : List ((Lattice N × Bool) × Fin 3)) (m : ℝ) :
    (chiralPolynomial cut U s w v).eval m =
      chiralMass cut U (chiralRaise s (fun _ => m^2) w) v := by
  induction w generalizing v with
  | nil => simp [chiralPolynomial,chiralRaise]
  | cons p w ih =>
    rw [chiralPolynomial,eval_add,eval_mul,eval_pow,eval_X,ih,ih,
      chiralRaise,chiralMass_step]

private theorem chiralPolynomial_first (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (w v : List ((Lattice N × Bool) × Fin 3)) :
    (chiralPolynomial cut U s w v).coeff 0 = chiralMass cut U s v ∧
      (chiralPolynomial cut U s w v).coeff 2 =
        (w.map fun p => chiralMass cut U s (p::v)).sum := by
  induction w generalizing v with
  | nil => simp [chiralPolynomial,coeff_C]
  | cons p w ih =>
    rw [chiralPolynomial,coeff_add,coeff_add,coeff_X_pow_mul',coeff_X_pow_mul']
    simp only [show ¬ 2 ≤ (0:ℕ) by decide,ite_false,if_pos le_rfl,Nat.sub_self,
      (ih v).1,(ih v).2,(ih (p::v)).1,zero_add,List.map_cons,List.sum_cons,add_comm,and_self]

variable (b : Bool) {d : ℕ}

private theorem chiralSites_raise (m : ℝ) :
    chiralRaise (chiralBase N b) (fun _ => m^2) (chiralSites N b) =
      fun p => if p.1.2 = b then m^2 else 1 := by
  funext p
  rw [chiralSites,chiralRaise_nodup _ _ _ (Finset.nodup_toList _)]
  by_cases hp : p.1.2 = b <;> simp [chiralBase,hp]

private theorem chiralPolynomial_identity (hu : Regular U)
    (hi : latticeIndex cut U = 2 * (if b then -1 else 1 : ℂ) * d) :
    massPoly cut U =
      X^d * chiralPolynomial cut U (chiralBase N b) (chiralSites N b) [] := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Iio_infinite (1:ℝ)).mono ?_
  intro m hm
  change (massPoly cut U).eval m = _
  rw [eval_mul,eval_pow,eval_X,chiralPolynomial_eval,chiralSites_raise]
  exact chiralMass_axial cut U b hu hi m hm

/-- The two potentially leading coefficients as positive readings with the opposite
chirality saturated. These are identities even if the first coefficient is zero. -/
theorem massPoly_chiral_coeff (hu : Regular U)
    (hi : latticeIndex cut U = 2 * (if b then -1 else 1 : ℂ) * d) :
    (massPoly cut U).coeff d = chiralMass cut U (chiralBase N b) [] ∧
    (massPoly cut U).coeff (d+2) =
      ((chiralSites N b).map fun p => chiralMass cut U (chiralBase N b) [p]).sum := by
  rw [chiralPolynomial_identity cut U b hu hi,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
    Nat.add_comm d 2,coeff_X_pow_mul]
  exact chiralPolynomial_first cut U _ _ []

/-- Using all one-pair readings individually retains the finite polynomial bound
before the exponential estimate. No division, no spectral gap. -/
theorem massPoly_chiral_product (hu : Regular U)
    (hi : latticeIndex cut U = 2 * (if b then -1 else 1 : ℂ) * d) (m : ℝ) (hm : 0 ≤ m) :
    (massPoly cut U).eval m * (massPoly cut U).coeff d ^ (chiralSites N b).length ≤
      m^d * (massPoly cut U).coeff d *
        ((chiralSites N b).map fun p =>
          (massPoly cut U).coeff d + m^2 * chiralMass cut U (chiralBase N b) [p]).prod := by
  have h := chiralMass_growth cut U (chiralBase N b) [] (fun _ => m^2) hu
    (fun i => by unfold chiralBase; split <;> norm_num) (fun _ => sq_nonneg m)
    (chiralSites N b) (by
      intro p hp q hq
      simp [chiralSites] at hp hq
      exact hp.trans hq.symm)
  have hcoeff := (massPoly_chiral_coeff cut U b hu hi).1
  have he : (massPoly cut U).eval m = m^d *
      chiralMass cut U (chiralRaise (chiralBase N b) (fun _ => m^2) (chiralSites N b)) [] := by
    rw [chiralPolynomial_identity cut U b hu hi,eval_mul,eval_pow,eval_X,chiralPolynomial_eval]
  rw [hcoeff,he,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hm _)

private theorem chiralPolynomial_all (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (w v : List ((Lattice N × Bool) × Fin 3)) (j : ℕ) :
    (chiralPolynomial cut U s w v).coeff (2*j) =
      ((w.sublistsLen j).map fun u => chiralMass cut U s (u ++ v)).sum := by
  induction w generalizing j v with
  | nil =>
    cases j with
    | zero => simp [chiralPolynomial]
    | succ j => simp [chiralPolynomial,coeff_C]
  | cons p w ih =>
    cases j with
    | zero =>
      simpa only [Nat.mul_zero,List.sublistsLen_zero,List.map_singleton,List.sum_singleton,
        List.nil_append] using (chiralPolynomial_first cut U s (p::w) v).1
    | succ j =>
      rw [chiralPolynomial,coeff_add,Nat.mul_succ,coeff_X_pow_mul,
        ← Nat.mul_succ,ih,ih,List.sublistsLen_succ_cons,List.map_append,List.sum_append,
        List.map_map]
      simp only [Function.comp_def,List.cons_append,chiralMass_move cut U s v p]

/-- Every higher mass coefficient is the sum of the corresponding fixed-size
subsets on the specified chirality, with the opposite source fixed at one. -/
theorem massPoly_chiral_all (hu : Regular U)
    (hi : latticeIndex cut U = 2 * (if b then -1 else 1 : ℂ) * d) (j : ℕ) :
    (massPoly cut U).coeff (d+2*j) =
      (((chiralSites N b).sublistsLen j).map (chiralMass cut U (chiralBase N b))).sum := by
  rw [chiralPolynomial_identity cut U b hu hi,Nat.add_comm d _,coeff_X_pow_mul,
    chiralPolynomial_all]
  simp only [List.append_nil]

end
end Paper.Occupied
