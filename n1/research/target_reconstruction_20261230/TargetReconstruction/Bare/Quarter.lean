import TargetReconstruction.Bare.Nodes

/-! # Quarter turns of bare lattice polynomials -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareQuarter
open Classical

variable {N : ℕ+} {i j : Fin 4}

def rot (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ := fun l k =>
  if l = j then (if k = i then 1 else 0)
  else if l = i then (if k = j then -1 else 0)
  else if k = l then 1 else 0

lemma rot_apply (i j : Fin 4) (z : Point) (k : Fin 4) :
    (rot i j *ᵥ z) k = if k = j then z i else if k = i then -z j else z k := by
  by_cases hj : k = j <;> by_cases hi : k = i <;>
    simp [mulVec, dotProduct, rot, hj, hi, ite_mul]

lemma turns (ne : i ≠ j) {A B : SL2} (q : QuarterLift i j A B) :
    Turns A B ((rot i j).map Int.cast) := by
  intro y
  rw [← quarterPoints i j ne A B q y]
  congr 1
  ext k
  by_cases hj : k = j <;> by_cases hi : k = i <;>
    simp [quarterPoint, mulVec, dotProduct, rot, hj, hi, ite_mul, Int.cast_ite]

-- Negation displaces the chosen lift by one period exactly on the even seam.
lemma neg_lift (j : Fin 4) (x : Lattice N) :
    (-(x j)).valMinAbs = -(x j).valMinAbs + (if AtQuarterSeam j x then (N.val : ℤ) else 0) := by
  have hn := N.pos
  have hr := (x j).valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at hr
  have he : x j = ((N.val / 2 : ℕ) : ZMod N.val) ↔
      (x j).valMinAbs = ((N.val / 2 : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_spec, Int.cast_natCast, Set.mem_Ioc]
    exact (and_iff_left (by omega)).symm
  rw [ZMod.valMinAbs_spec, Set.mem_Ioc]
  simp only [AtQuarterSeam, AtSeam, he, Nat.even_iff]
  split_ifs <;> refine ⟨by simp, by omega⟩

def shift (x : Lattice N) (z : Point) : Lattice N := fun k => x k + (z k : ZMod N.val)

def sign (j : Fin 4) (x : Lattice N) : ℂ := if AtQuarterSeam j x then -1 else 1

lemma period (t : ℤ) (u : ZMod N.val) (hu : (t : ZMod N.val) = u) (k : ℤ)
    (hk : t - u.valMinAbs = (N.val : ℤ) * k) :
    seamSign N t = (if Even k then 1 else -1) := by
  have hn : (N.val : ℤ) ≠ 0 := by positivity
  unfold seamSign
  rw [hu, hk, Int.mul_ediv_cancel_left _ hn]
  split_ifs with h
  · exact (Int.natAbs_even.mpr h).neg_one_pow
  · exact (Nat.not_even_iff_odd.mp (mt Int.natAbs_even.mp h)).neg_one_pow

lemma neg_sign (j : Fin 4) (x : Lattice N) (z : Point) :
    seamSign N ((x j).valMinAbs + z j) * sign j (shift x z) =
      sign j x * seamSign N ((-x j).valMinAbs + -z j) := by
  have hu : (((x j).valMinAbs + z j : ℤ) : ZMod N.val) = shift x z j := by
    simp [shift]
  have hv : (((-x j).valMinAbs + -z j : ℤ) : ZMod N.val) = -shift x z j := by
    simp [shift, add_comm]
  obtain ⟨k, hk⟩ : (N.val : ℤ) ∣ (x j).valMinAbs + z j - (shift x z j).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hu]
  let k' := -k + (if AtQuarterSeam j x then (1 : ℤ) else 0) -
    (if AtQuarterSeam j (shift x z) then (1 : ℤ) else 0)
  have hk' : (-x j).valMinAbs + -z j - (-shift x z j).valMinAbs = (N.val : ℤ) * k' := by
    rw [neg_lift, neg_lift]
    unfold k'
    rw [mul_sub, mul_add, mul_neg, ← hk]
    split_ifs <;> ring
  rw [period _ _ hu k hk, period _ _ hv k' hk']
  simp only [sign, k', Int.even_iff]
  split_ifs <;> first | omega | norm_num

def weight (x : Lattice N) (z : Point) : ℂ := ∏ k, seamSign N ((x k).valMinAbs + z k)

lemma weight_turn (ne : i ≠ j) (x : Lattice N) (z : Point) :
    weight x z * sign j (shift x z) =
      sign j x * weight (quarterSite i j x) (rot i j *ᵥ z) := by
  have prod (c : ℂ) : c = ∏ k : Fin 4, if k = j then c else 1 := by simp
  unfold weight
  rw [prod (sign j (shift x z)), prod (sign j x),
    ← Equiv.prod_comp (Equiv.swap i j)
      (fun k => seamSign N ((quarterSite i j x k).valMinAbs + (rot i j *ᵥ z) k)),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hj : k = j
  · subst k
    simpa [quarterSite, rot_apply, ne] using neg_sign j x z
  by_cases hi : k = i
  · subst k
    simp [quarterSite, rot_apply, ne]
  simp [quarterSite, rot_apply, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

lemma shift_turn (i j : Fin 4) (x : Lattice N) (z : Point) :
    quarterSite i j (shift x z) = shift (quarterSite i j x) (rot i j *ᵥ z) := by
  funext k
  simp only [shift, quarterSite, rot_apply]
  split_ifs <;> simp [add_comm]

def fine (x : Paper.Lattice N) (y : Point) : Paper.Lattice (N*2) := fun k =>
  ((2 * (x k).valMinAbs + y k : ℤ) : ZMod (N*2 : ℕ+).val)

lemma fine_step (x : Lattice N) (y : Point) (j : Fin 4) :
    fine x (y + Pi.single j 1) = fine x y + unitStep j := by
  funext k
  by_cases h : k = j
  · simp [fine, unitStep, h, ← add_assoc]
    have e (n : ℕ) (a : ℤ) : ((a + 1 : ℤ) : ZMod n) = (a : ZMod n) + 1 := by simp
    exact e _ _
  · simp [fine, unitStep, h]
    exact (add_zero _).symm

lemma fine_turn (i j : Fin 4) (x : Lattice N) (y : Point) :
    quarterFine i j (fine x y) = fine (quarterSite i j x) (aboutOne (rot i j) y) := by
  have hz : (2 : ZMod (N*2 : ℕ+).val) * (N.val : ZMod (N*2 : ℕ+).val) = 0 := by
    have h := ZMod.natCast_self (N*2 : ℕ+).val
    change ((N.val * 2 : ℕ) : ZMod (N*2 : ℕ+).val) = 0 at h
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h
  funext k
  by_cases hj : k = j
  · simp [quarterFine, fine, aboutOne, quarterSite, rot_apply, hj]
  by_cases hi : k = i
  · simp only [quarterFine, fine, aboutOne, quarterSite, rot_apply, if_neg hj, if_pos hi, neg_lift]
    have e (n : ℕ) (a b d : ℤ) (hd : (2 : ZMod n) * (d : ZMod n) = 0) :
        (2 : ZMod n) - ((2 * a + b : ℤ) : ZMod n) =
          ((2 * (-a + d) + (1 + -(b - 1)) : ℤ) : ZMod n) := by
      push_cast
      linear_combination -hd
    apply e
    split_ifs
    · rw [Int.cast_natCast]
      exact hz
    · rw [Int.cast_zero, mul_zero]
  simp [quarterFine, fine, aboutOne, quarterSite, rot_apply, hj, hi]

lemma pull (ne : i ≠ j) (x : Lattice N) (U : GaugeField (N*2)) :
    PulledBack (rot i j) (seenLinks (quarterSite i j x) U) (seenLinks x (quarterLinks i j U)) := by
  intro y k l
  change (rot i j l k = 1 → quarterLinks i j U (fine x y,k) =
    U (fine (quarterSite i j x) (aboutOne (rot i j) y),l)) ∧
    (rot i j l k = -1 → quarterLinks i j U (fine x y,k) =
      (U (fine (quarterSite i j x) (aboutOne (rot i j) (y + Pi.single k 1)),l))⁻¹)
  rw [← fine_turn, ← fine_turn, fine_step]
  constructor
  · intro h
    have hk : k ≠ j := by unfold rot at h; split_ifs at h <;> omega
    have hl : (if k = i then j else k) = l := by unfold rot at h; split_ifs at * <;> omega
    simp only [quarterLinks, if_neg hk, hl]
  · intro h
    have e : k = j ∧ l = i := by unfold rot at h; split_ifs at h; omega
    simp [quarterLinks, e.1, e.2]

lemma turn_generator (i j : Fin 4) (x : Lattice N) (α : Fin 4) (a : Fin 3) :
    quarterGluino i j (gluino (x,α,a)) =
      (if AtQuarterSeam j x then -1 else 1 : ℂ) • ∑ β, quarterSpin i j α β • gluino (quarterSite i j x,β,a) := by
  unfold quarterGluino gluino
  rw [ExteriorAlgebra.map_apply_ι, LinearMap.sum_apply, Finset.sum_eq_single (x,α,a)]
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same,
      one_smul, map_sum, map_smul, Finset.smul_sum, mul_smul]
  · intro p _ hp
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hp,
      zero_smul, Finset.sum_const_zero]
  · simp

lemma seen (x : Lattice N) (z : Point) (α : Fin 4) (a : Fin 3) :
    seenGluinos x (bareGluino (z,α,a)) = weight x z • gluino (shift x z,α,a) := by
  simp only [seenGluinos, bareGluino, ExteriorAlgebra.map_apply_ι,
    Finsupp.linearCombination_single, one_smul, map_smul, gluino, weight]
  rfl

lemma turned (i j : Fin 4) (z : Point) (α : Fin 4) (a : Fin 3) :
    turnGluinos (rot i j) (quarterSpin i j) (bareGluino (z,α,a)) =
      ∑ β, quarterSpin i j α β • bareGluino (rot i j *ᵥ z,β,a) := by
  simp only [turnGluinos, bareGluino, ExteriorAlgebra.map_apply_ι,
    Finsupp.linearCombination_single, one_smul, map_sum, map_smul]

def parity (j : Fin 4) (x : Lattice N) : Grassmann N →ₐ[ℂ] Grassmann N :=
  if AtQuarterSeam j x then gluinoParity else AlgHom.id ℂ _

lemma parity_apply (j : Fin 4) (x : Lattice N) (p : Component N) :
    parity j x (gluino p) = sign j x • gluino p := by
  by_cases h : AtQuarterSeam j x <;>
    simp [parity, sign, h, gluinoParity, gluino, ExteriorAlgebra.map_apply_ι]

lemma commute (ne : i ≠ j) (x : Lattice N) :
    (quarterGluino i j).comp (seenGluinos x) =
      (parity j x).comp ((seenGluinos (quarterSite i j x)).comp
        (turnGluinos (rot i j) (quarterSpin i j))) := by
  apply ExteriorAlgebra.hom_ext
  apply Finsupp.lhom_ext
  rintro ⟨z,α,a⟩ c
  have hc : Finsupp.single (z,α,a) c = c • Finsupp.single (z,α,a) (1 : ℂ) := by
    simp
  rw [hc, map_smul, map_smul]
  apply congrArg (c • ·)
  change quarterGluino i j (seenGluinos x (bareGluino (z,α,a))) =
    parity j x (seenGluinos (quarterSite i j x)
      (turnGluinos (rot i j) (quarterSpin i j) (bareGluino (z,α,a))))
  rw [seen, map_smul, turn_generator, shift_turn, smul_smul, turned]
  rw [show (if AtQuarterSeam j (shift x z) then -1 else 1 : ℂ) = sign j (shift x z) from rfl,
    weight_turn ne]
  simp only [map_sum, map_smul, seen, parity_apply, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro β _
  congr 1
  ring

end BareQuarter

open BareQuarter in
theorem bareQuarter : BareQuarter := by
  classical
  intro N i j ne A B q v v' hv x U
  have hs : liftSpin A B = quarterSpin i j := q
  unfold bareField
  rw [hv (rot i j) (turns ne q) _ _ (pull ne x U), hs]
  have h := DFunLike.congr_fun (commute ne x) (v.val (seenLinks x (quarterLinks i j U)))
  by_cases hx : AtQuarterSeam j x <;> simpa only [AlgHom.comp_apply, parity, hx,
    if_true, if_false, AlgHom.id_apply] using h

end
end TargetReconstruction
