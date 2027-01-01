import Step05ActualNativeLocalProductDerivativeOrder432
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

theorem rawTopNativeOrderedLocalProductWeightedJet432(K:ℕ)(fs:List ((X→A)×ℝ))(x:X)
    (hD:∀f∈fs,0≤f.2)
    (hf:∀f∈fs,ContDiffAt ℝ K f.1 x)
    (hB:∀f∈fs,∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f.1 x‖≤f.2^k)
    (k:ℕ)(hk:k≤K):
    ‖iteratedFDeriv ℝ k (rawTopNativeOrderedFunctionProduct432 (fs.map Prod.fst)) x‖≤(fs.map Prod.snd).sum^k:=by
  induction fs generalizing k with
  | nil=>
    have he:rawTopNativeOrderedFunctionProduct432 (([]:List ((X→A)×ℝ)).map Prod.fst)=(fun _=>1):=rfl
    rw [he]
    simp only [List.map_nil,List.sum_nil]
    by_cases hk0:k=0
    · subst k; simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hk0]
      simp [hk0]
  | cons f fs ih=>
    have hf1:=hf f (by simp)
    have hD1:0≤f.2:=hD f (by simp)
    have hD2:∀g∈fs,0≤g.2:=fun g hg=>hD g (by simp [hg])
    have hf2:∀g∈fs,ContDiffAt ℝ K g.1 x:=fun g hg=>hf g (by simp [hg])
    have hg:=rawTopNativeOrderedFunctionProductContDiffAtOrder432 K (fs.map Prod.fst) x (by
      intro g h; obtain ⟨q,hq,rfl⟩:=List.mem_map.mp h;exact hf2 q hq)
    have hB1:∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j f.1 x‖≤f.2^j:=fun j hj=>hB f (by simp) j hj
    have hB2:∀g∈fs,∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j g.1 x‖≤g.2^j:=fun g hg j hj=>hB g (by simp [hg]) j hj
    have hsum:0≤(fs.map Prod.snd).sum:=List.sum_nonneg (by intro a ha;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha;exact hD2 q hq)
    have he:rawTopNativeOrderedFunctionProduct432 ((f::fs).map Prod.fst)=(fun y=>f.1 y*rawTopNativeOrderedFunctionProduct432 (fs.map Prod.fst) y):=rfl
    rw [he]
    simp only [List.map_cons,List.sum_cons]
    have hfU:ContDiffWithinAt ℝ K f.1 Set.univ x:=hf1.contDiffWithinAt
    have hgU:ContDiffWithinAt ℝ K (rawTopNativeOrderedFunctionProduct432 (fs.map Prod.fst)) Set.univ x:=hg.contDiffWithinAt
    obtain ⟨u,hu,hux,hFu⟩:=hfU.contDiffOn' (m:=(K:ℕ∞ω)) le_rfl (by simp)
    obtain ⟨v,hv,hvx,hGv⟩:=hgU.contDiffOn' (m:=(K:ℕ∞ω)) le_rfl (by simp)
    have hF:ContDiffOn ℝ K f.1 u:=by simpa using hFu
    have hG:ContDiffOn ℝ K (rawTopNativeOrderedFunctionProduct432 (fs.map Prod.fst)) v:=by simpa using hGv
    have ho:IsOpen (u∩v):=hu.inter hv
    have hx:x∈u∩v:=⟨hux,hvx⟩
    have hh:=norm_iteratedFDerivWithin_mul_le
      (hF.mono Set.inter_subset_left) (hG.mono Set.inter_subset_right)
      ho.uniqueDiffOn hx (show (k:ℕ∞ω)≤K by exact_mod_cast hk)
    simp_rw [iteratedFDerivWithin_of_isOpen _ ho hx] at hh
    refine hh.trans ?_
    calc
      _≤∑i∈Finset.range (k+1),(k.choose i:ℝ)*f.2^i*(fs.map Prod.snd).sum^(k-i):=by
        apply Finset.sum_le_sum
        intro i hi
        have hil:i≤k:=by simpa using hi
        have hb:=ih hD2 hf2 hB2 (k-i) (by omega)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hB1 i (hil.trans hk)) (by positivity))
          hb (norm_nonneg _) (by positivity)
      _=(f.2+(fs.map Prod.snd).sum)^k:=by
        simpa [mul_assoc,mul_comm,mul_left_comm] using (add_pow f.2 (fs.map Prod.snd).sum k).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOrderedLocalProductWeightedJet432
