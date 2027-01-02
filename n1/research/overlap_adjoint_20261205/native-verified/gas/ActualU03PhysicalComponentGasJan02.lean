import XuGap.Sprint23ConnectedExclusion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
The exact finite scalar body of the actual post-Wick regular component gas
is Sprint23.gas on original full physical supports. This rescaling lemma
only receives the actual completed component hit bound; it does not prove
the numerical integrated component emitter.
-/
noncomputable section
namespace XuGap.ActualU03PhysicalComponentGasJan02
open Finset
open XuGap.Sprint23
open scoped BigOperators

variable {I V : Type*} [DecidableEq V]

def capBall (b : ℕ) : ℝ := (((2*b+1)^4 : ℕ) : ℝ)
def radius (b : ℕ) : ℝ := 1 / (4 * capBall b)

theorem capBall_pos (b : ℕ) : 0 < capBall b := by
  unfold capBall
  positivity

theorem capBall_ge_one (b : ℕ) : 1 ≤ capBall b := by
  unfold capBall
  exact_mod_cast (show 1 ≤ (2*b+1)^4 by
    have h : 0 < (2*b+1)^4 := by positivity
    omega)

theorem radius_pos (b : ℕ) : 0 < radius b := by
  unfold radius
  have h := capBall_pos b
  positivity

theorem radius_le_one (b : ℕ) : radius b ≤ 1 := by
  unfold radius
  have h := capBall_pos b
  apply (div_le_iff₀ (by positivity)).2
  linarith [capBall_ge_one b]

theorem radius_cost (b : ℕ) : 2 * radius b * capBall b ≤ 1 := by
  unfold radius
  have h := (capBall_pos b).ne'
  have he : 2 * (1 / (4 * capBall b)) * capBall b = (1:ℝ)/2 := by
    field_simp [h] <;> ring
  rw [he]
  norm_num

theorem full_support_weight (X : Finset V) (n b : ℕ)
    (hcard : (X.card : ℝ) ≤ capBall b * (n:ℝ)) :
    (1 + 2 * radius b)^X.card ≤ Real.exp (n:ℝ) := by
  have hu := (radius_pos b).le
  have h := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * radius b)
  have h' := mul_le_mul_of_nonneg_right (radius_cost b) (Nat.cast_nonneg n)
  have hcost : (X.card : ℝ) * (2 * radius b) ≤ n := by
    calc
      _ ≤ (capBall b * (n:ℝ)) * (2 * radius b) := h
      _ = (2 * radius b * capBall b) * (n:ℝ) := by ring
      _ ≤ 1 * (n:ℝ) := h'
      _ = (n:ℝ) := one_mul _
  calc
    _ ≤ (Real.exp (2 * radius b))^X.card :=
      pow_le_pow_left₀ (by positivity) (by
        simpa [add_comm] using Real.add_one_le_exp (2 * radius b)) _
    _ = Real.exp ((X.card:ℝ) * (2 * radius b)) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp_of_le hcost

/-- The complete actual component-supported budget: the physical support
is the *entire* queried support, and its certified connected cover is the
source of the exponential weight. -/
theorem actual_budget (X : I → Finset V) (cover : I → ℕ)
    (a : I → ℂ) (A : Finset I) (b : ℕ)
    (hcard : ∀ i ∈ A, ((X i).card:ℝ) ≤ capBall b * (cover i:ℝ))
    (hcap : ∀ x, (∑ i ∈ hits X A x, ‖a i‖ * Real.exp (cover i:ℝ)) ≤ radius b / 8) :
    ∀ x, budget X (radius b) a (hits X A x) ≤ radius b / 8 := by
  intro x
  apply le_trans _ (hcap x)
  unfold budget
  refine sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact full_support_weight (X i) (cover i) b (hcard i (Finset.mem_filter.mp hi).1)

theorem actual_regular_gas_unit (X : I → Finset V) (cover : I → ℕ)
    (a : I → ℂ) (A : Finset I) (b : ℕ)
    (hx : ∀ i ∈ A, (X i).Nonempty)
    (hcard : ∀ i ∈ A, ((X i).card:ℝ) ≤ capBall b * (cover i:ℝ))
    (hcap : ∀ x, (∑ i ∈ hits X A x, ‖a i‖ * Real.exp (cover i:ℝ)) ≤ radius b / 8) :
    IsUnit (gas X a A) ∧
      ∀ D : Finset V, ‖avoid X a A D‖ ≤ (1+radius b)^D.card := by
  have hb := actual_budget X cover a A b hcard hcap
  have hd : ∀ x, budget X (radius b) (a-a) (hits X A x) ≤ 0 * radius b / 8 := by
    intro x
    simp [budget]
  have e := connected_exclusion (radius_pos b).le (radius_le_one b) (le_refl (0:ℝ))
    hx hb hb hd
  exact ⟨e.1, fun D => (e.2.2 D).1⟩

/-- The actual U01 site is literally this fourfold Fin product, not a
new lattice. A periodic b-ball is the image of all signed offsets
in [-b,b]^4. The added multiple of n only avoids natural subtraction
underflow before taking the residue. -/
abbrev PhysicalSite (n : ℕ) := Fin n × Fin n × Fin n × Fin n
abbrev BallOffset (b : ℕ) := Fin (2*b+1) × Fin (2*b+1) × Fin (2*b+1) × Fin (2*b+1)

def shiftCoordinate {n b : ℕ} [NeZero n] (x : Fin n) (d : Fin (2*b+1)) : Fin n :=
  ⟨(x.val + d.val + n*(b+1) - b) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

def shiftedSite {n b : ℕ} [NeZero n] (x : PhysicalSite n) (d : BallOffset b) : PhysicalSite n :=
  (shiftCoordinate (b := b) x.1 d.1, shiftCoordinate (b := b) x.2.1 d.2.1,
   shiftCoordinate (b := b) x.2.2.1 d.2.2.1, shiftCoordinate (b := b) x.2.2.2 d.2.2.2)

def nativeBall {n : ℕ} [NeZero n] (b : ℕ) (x : PhysicalSite n) : Finset (PhysicalSite n) :=
  (Finset.univ : Finset (BallOffset b)).image (shiftedSite (b := b) x)

theorem nativeBall_card {n : ℕ} [NeZero n] (b : ℕ) (x : PhysicalSite n) :
    (nativeBall b x).card ≤ (2*b+1)^4 := by
  calc
    _ ≤ (Finset.univ : Finset (BallOffset b)).card := Finset.card_image_le
    _ = (2*b+1)^4 := by
      simp [BallOffset, pow_succ, Nat.mul_assoc]

/-- True complete physical read footprint and chosen connected cover
certificate. Corrected component generation must produce its own
reads and actual centers; the cap is no longer an arbitrary cardinal
inequality. Connectedness is not needed for the cardinal bound. -/
structure PhysicalFootprint (n b : ℕ) [NeZero n] where
  reads : Finset (PhysicalSite n)
  centers : Finset (PhysicalSite n)
  covers : reads ⊆ centers.biUnion (nativeBall b)

theorem footprint_card {n b : ℕ} [NeZero n] (F : PhysicalFootprint n b) :
    F.reads.card ≤ (2*b+1)^4 * F.centers.card := by
  calc
    _ ≤ (F.centers.biUnion (nativeBall b)).card := Finset.card_le_card F.covers
    _ ≤ ∑ x ∈ F.centers, (nativeBall b x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ F.centers, (2*b+1)^4 := by
      exact Finset.sum_le_sum fun x _ => nativeBall_card b x
    _ = (2*b+1)^4 * F.centers.card := by
      simp [Nat.mul_comm]

/-- Actual footprint-specialized finite gas receiver, requiring only the
actual rooted completed-component coefficient cap and the actual cover
witness. No abstract support cardinal hypothesis remains. -/
theorem physical_footprint_gas_unit {n b : ℕ} [NeZero n]
    (stamps : I → PhysicalFootprint n b)
    (a : I → ℂ) (A : Finset I)
    (hx : ∀ i ∈ A, (stamps i).reads.Nonempty)
    (hcap : ∀ x, (∑ i ∈ hits (fun i => (stamps i).reads) A x,
      ‖a i‖ * Real.exp ((stamps i).centers.card:ℝ)) ≤ radius b / 8) :
    IsUnit (gas (fun i => (stamps i).reads) a A) ∧
      ∀ D : Finset (PhysicalSite n),
        ‖avoid (fun i => (stamps i).reads) a A D‖ ≤ (1+radius b)^D.card := by
  apply actual_regular_gas_unit (fun i => (stamps i).reads)
    (fun i => (stamps i).centers.card) a A b hx _ hcap
  intro i _
  unfold capBall
  exact_mod_cast footprint_card (stamps i)

end XuGap.ActualU03PhysicalComponentGasJan02
end
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.full_support_weight
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.actual_budget
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.actual_regular_gas_unit

#print axioms XuGap.ActualU03PhysicalComponentGasJan02.nativeBall_card
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.footprint_card
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.physical_footprint_gas_unit
