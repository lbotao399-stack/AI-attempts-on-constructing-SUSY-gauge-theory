import Step05ActualNativeProductDerivativeFour432
import Mathlib.Tactic

/-! Derivative norm of an ordered noncommutative product at a point.
All zero-order factors have norm≤1; derivative growth is polynomial
in the actual number of occurrences, not an exponential count.
This is a generic bounded-product receiver, for later real compact
SU2 physical path matrices. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff Topology
variable {X A:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedRing A][NormedAlgebra ℝ A][NormOneClass A]

theorem rawTopNativeOrderedFunctionProductContDiffAtOrder432(K:ℕ)(fs:List (X→A))(x:X)
    (hf:∀f∈fs,ContDiffAt ℝ K f x):ContDiffAt ℝ K (rawTopNativeOrderedFunctionProduct432 fs) x:=by
  induction fs with
  | nil=>exact contDiffAt_const
  | cons f fs ih=>
    have h1:=hf f (by simp)
    have h2:=ih (fun g hg=>hf g (by simp [hg]))
    exact h1.mul h2

theorem rawTopNativeOrderedLocalProductDerivativePriceOrder432(K:ℕ)(fs:List (X→A))(x:X)(D:ℝ)(hD:0≤D)
    (hf:∀f∈fs,ContDiffAt ℝ K f x)
    (hB:∀f∈fs,∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f x‖≤D^k)
    (k:ℕ)(hk:k≤K):
    ‖iteratedFDeriv ℝ k (rawTopNativeOrderedFunctionProduct432 fs) x‖≤((fs.length:ℝ)*D)^k:=by
  induction fs generalizing k with
  | nil=>
    have he:rawTopNativeOrderedFunctionProduct432 ([]:List (X→A))=(fun _=>1):=rfl
    rw [he]
    simp only [List.length_nil,Nat.cast_zero]
    by_cases hk0:k=0
    · subst k; simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hk0]
      simp [hk0]
  | cons f fs ih=>
    have hf1:=hf f (by simp)
    have hf2:∀g∈fs,ContDiffAt ℝ K g x:=fun g hg=>hf g (by simp [hg])
    have hg:=rawTopNativeOrderedFunctionProductContDiffAtOrder432 K fs x hf2
    have hB1:∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j f x‖≤D^j:=fun j hj=>hB f (by simp) j hj
    have hB2:∀g∈fs,∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j g x‖≤D^j:=fun g hg j hj=>hB g (by simp [hg]) j hj
    have he:rawTopNativeOrderedFunctionProduct432 (f::fs)=(fun y=>f y*rawTopNativeOrderedFunctionProduct432 fs y):=rfl
    rw [he]
    simp only [List.length_cons]
    have hfU:ContDiffWithinAt ℝ K f Set.univ x:=hf1.contDiffWithinAt
    have hgU:ContDiffWithinAt ℝ K (rawTopNativeOrderedFunctionProduct432 fs) Set.univ x:=hg.contDiffWithinAt
    obtain ⟨u,hu,hux,hFu⟩:=hfU.contDiffOn' (m:=(K:ℕ∞ω)) le_rfl (by simp)
    obtain ⟨v,hv,hvx,hGv⟩:=hgU.contDiffOn' (m:=(K:ℕ∞ω)) le_rfl (by simp)
    have hF:ContDiffOn ℝ K f u:=by simpa using hFu
    have hG:ContDiffOn ℝ K (rawTopNativeOrderedFunctionProduct432 fs) v:=by simpa using hGv
    have ho:IsOpen (u∩v):=hu.inter hv
    have hx:x∈u∩v:=⟨hux,hvx⟩
    have hh:=norm_iteratedFDerivWithin_mul_le
      (hF.mono Set.inter_subset_left) (hG.mono Set.inter_subset_right)
      ho.uniqueDiffOn hx (show (k:ℕ∞ω)≤K by exact_mod_cast hk)
    simp_rw [iteratedFDerivWithin_of_isOpen _ ho hx] at hh
    refine hh.trans ?_
    calc
      _≤∑i∈Finset.range (k+1),(k.choose i:ℝ)*D^i*((fs.length:ℝ)*D)^(k-i):=by
        apply Finset.sum_le_sum
        intro i hi
        have hil:i≤k:=by simpa using hi
        have hb:=ih hf2 hB2 (k-i) (by omega)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hB1 i (hil.trans hk)) (by positivity))
          hb (norm_nonneg _) (by positivity)
      _=(D+(fs.length:ℝ)*D)^k:=by
        simpa [mul_assoc,mul_comm,mul_left_comm] using (add_pow D ((fs.length:ℝ)*D) k).symm
      _=(((fs.length+1:ℕ):ℝ)*D)^k:=by push_cast;ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOrderedLocalProductDerivativePriceOrder432
