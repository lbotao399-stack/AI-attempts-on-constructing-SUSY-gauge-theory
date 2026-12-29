import XuGap.Sprint01OrderedInsertion

/-!
# Skew infinitesimal insertion in the original exterior algebra

Append j and then k to the right of the entire measured word. Both
contractions contribute the same sign. This calculation fixes the
factor 1/2 without an inverse on any rank stratum.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

def appendPair (A : Op n) (V : Ket (Slot n)) : Ket (Slot n) :=
  (2:ℂ)⁻¹ • ∑ k, ∑ j, A j k • (V.comp (raw (unitRow k))).comp (raw (unitRow j))

theorem appendValue (A : Op n) (V : Ket (Slot n)) (a : Bra (Slot n)) :
    appendPair A V a = (2:ℂ)⁻¹ *
      ∑ k, ∑ j, A j k * V (raw (unitRow k) (raw (unitRow j) a)) := by
  simp only [appendPair, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, smul_eq_mul]

theorem rowCoordinates (A : Op n) (V : Ket (Slot n)) (z : Test (Slot n)) (a : Bra (Slot n)) :
    V (raw (z ᵥ* A) a) = ∑ k, ∑ j, z j * A j k * V (raw (unitRow k) a) := by
  have hz := congrArg raw (unitExpansion (z ᵥ* A))
  simp only [map_sum, map_smul, unitRow, dotProduct_single, mul_one] at hz
  rw [← hz]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Matrix.vecMul, dotProduct, sum_mul, unitRow]

theorem restorePair (M : Op n) (V : Ket (Slot n))
    (h : ∀ z a, V (remove z a) = V (raw (z ᵥ* M) a))
    (z : Test (Slot n)) (a : Bra (Slot n)) (j k : Slot n) :
    V (raw (unitRow k) (raw (unitRow j) (remove z a))) =
      V (raw (unitRow k) (raw (unitRow j) (raw (z ᵥ* M) a))) +
        z j * V (raw (unitRow k) a) - z k * V (raw (unitRow j) a) := by
  let u := unitRow j
  let v := unitRow k
  have t := h z (raw v (raw u a))
  rw [remove_raw, remove_raw, map_sub, map_smul, map_sub, map_smul, map_sub, map_smul,
    smul_eq_mul, smul_eq_mul, raw_anti v (z ᵥ* M), raw_anti u (z ᵥ* M),
    map_neg, map_neg, map_neg, neg_neg] at t
  have hu : z ⬝ᵥ u = z j := by rw [show u = Pi.single j (1:ℂ) from rfl, dotProduct_single, mul_one]
  have hv : z ⬝ᵥ v = z k := by rw [show v = Pi.single k (1:ℂ) from rfl, dotProduct_single, mul_one]
  rw [hu, hv] at t
  unfold u v at t
  linear_combination t

theorem appendContract (M A : Op n) (V : Ket (Slot n))
    (h : ∀ z a, V (remove z a) = V (raw (z ᵥ* M) a))
    (hs : ∀ j k, A j k = -A k j) (z : Test (Slot n)) (a : Bra (Slot n)) :
    appendPair A V (remove z a) =
      appendPair A V (raw (z ᵥ* M) a) + V (raw (z ᵥ* A) a) := by
  let p := fun k => V (raw (unitRow k) a)
  have hsum : ∑ k, ∑ j, A j k * (z k * p j) = -∑ k, ∑ j, A j k * (z j * p k) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by rw [hs j k, neg_mul, neg_neg]
  have hr : V (raw (z ᵥ* A) a) = ∑ k, ∑ j, A j k * (z j * p k) := by
    rw [rowCoordinates]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by unfold p; ring
  rw [appendValue, appendValue, hr]
  simp_rw [restorePair M V h z a]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [hsum]
  ring

variable [NeZero n]

theorem appendTop (A : Op n) (V : Ket (Slot n)) : appendPair A V (volumeBra n) = 0 := by
  have hz (f : Test (Slot n)) : raw f (volumeBra n) = 0 := by
    rw [volumeBra, raw_apply, ← blade_snoc]
    apply blade_excess
    rw [Fintype.card_congr (slotOrder n), Fintype.card_fin]
    exact Nat.lt_succ_self _
  simp only [appendValue, hz, map_zero, mul_zero, sum_const_zero]

omit [NeZero n] in
theorem appendMeasured (A : Op n) (V : Ket (Slot n)) (w i : Slot n) :
    appendPair A V (twoBlade w i) = (2:ℂ)⁻¹ * fourRead V A w i := by
  rw [appendValue, fourRead, contract]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [twoBlade, fourBlade, raw_apply, raw_apply, ← blade_append]
  apply congrArg (fun f => A j k * V (blade f))
  funext x
  fin_cases x <;> rfl

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.appendPair
#print axioms XuGap.Sprint01.appendValue
#print axioms XuGap.Sprint01.rowCoordinates
#print axioms XuGap.Sprint01.restorePair
#print axioms XuGap.Sprint01.appendContract
#print axioms XuGap.Sprint01.appendTop
#print axioms XuGap.Sprint01.appendMeasured
