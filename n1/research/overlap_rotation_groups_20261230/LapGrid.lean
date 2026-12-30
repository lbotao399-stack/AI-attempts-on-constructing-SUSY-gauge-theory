import LapCompress
import LapSpectrum

/-!
# Uniform bounds in the vertical strip independent of the size of the grid
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem grid : GridClaim := by
  intro H _ _ _ n v w s p
  let f : Fin (n+1) → H := fun i => v i
  let g : Fin (n+1) → H := fun i => v (i.val+1)
  let K := LinearMap.range (draw f)
  letI : FiniteDimensional ℂ K := finite_range f
  obtain ⟨A,a,b,c⟩ := compress f g (fun i => w i)
    (fun i j => s _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt))
    (fun i j => p _ (Nat.le_of_lt_succ i.isLt) _ (Nat.le_of_lt_succ j.isLt))
  let u : K := (draw f).rangeRestrict (Finsupp.single 0 1)
  have y (k : ℕ) (h : k ≤ n) :
      (A ^ k) u = (draw f).rangeRestrict (Finsupp.single ⟨k,Nat.lt_succ_of_le h⟩ 1) := by
    induction k with
    | zero => rw [pow_zero];rfl
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,ih (Nat.le_of_succ_le h)]
      apply c
      rw [sample,sample]
  have j (k : ℕ) (h : k ≤ n) : ((A ^ k) u : H) = v k := by
    rw [y k h]
    exact sample f ⟨k,Nat.lt_succ_of_le h⟩
  obtain ⟨F,d,t,l⟩ := interpolate a b u n
  refine ⟨K.subtypeL ∘ F, K.subtypeL.differentiable.comp d,fun k e h => ?_,fun z e h => ?_⟩
  · rw [Function.comp_apply,t k e]
    exact j k h
  · have zero : (u : H) = v 0 := sample f 0
    rw [← zero,← j n le_rfl]
    exact l z e h

#print axioms LocalHankel.grid
end LocalHankel
