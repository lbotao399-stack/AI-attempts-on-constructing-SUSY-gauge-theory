import XuGap.ActualOriginalRawEvenColumns
import XuGap.ActualOriginalVariationFromEq13
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H)

def actualRawWindowCore (e:ℝ) (j:ℕ) : H→ₗ[ℂ] T.resolution.smooth :=
  originalSmoothCut T (e*(j+2)) - if j=0 then 0 else originalSmoothCut T (e*j)

variable (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (F : ℕ→Module.End ℂ T.resolution.smooth) (d:ℕ)

def ActualRawEq13 : Prop :=
  ∀ N:ℕ,∃ C:ℝ,0≤C ∧ ∀ i j k (v:H),
    ‖actualEnergyWindow T (e i) j (F i (actualRawWindowCore T (e i) k v))‖≤
      C*(1+(j:ℝ)+k)^d/(1+|(j:ℝ)-k|)^N*‖v‖

theorem actualRawEq13_even (hRaw : ActualRawEq13 T e F d) :
    ∀ N:ℕ,∃ C:ℝ,0≤C ∧ ∀ i j k (v:H),
      ‖actualEvenWindow T (e i) j (F i (actualEvenWindowCore T (e i) k v))‖≤
        C*(1+((2*j:ℕ):ℝ)+((2*k:ℕ):ℝ))^d/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^N*‖v‖ := by
  intro N
  obtain ⟨C,hC,h⟩ := hRaw N
  exact ⟨C,hC,fun i j k v=>h i (2*j) (2*k) v⟩

include hp in
theorem actualOriginalColumnBounds_fromRawEq13 (hRaw : ActualRawEq13 T e F d) :
    OriginalColumnBounds T e F := by
  obtain ⟨C,hC,hNorm⟩ := actualOriginalColumn_poly_fromRawEven T e hp F d (actualRawEq13_even T e F d hRaw)
  refine ⟨fun l m=>⟨C*(1+(m:ℝ))^(d+1),by positivity,fun i v=>?_⟩,?_⟩
  · change ‖T.cut (e i*l) (originalUncutColumn T e F m i v)‖≤_
    exact ((T.cut_band (e i*l)).apply _).trans (hNorm m i v)
  · intro m δ hδ
    let B:=C*(1+(m:ℝ))^(d+1)
    have hB : ∀ i v,‖originalUncutColumn T e F m i v‖≤B*‖v‖ := hNorm m
    obtain ⟨K,hK,hTail⟩ := actualOriginalColumn_tail_fromRawEven T e hp F d
      (actualRawEq13_even T e F d hRaw) m B hB
    obtain ⟨N,hN⟩ := exists_nat_ge (2*K/δ)
    refine ⟨N,fun n k hn hk i v=>?_⟩
    let w:=originalUncutColumn T e F m i v
    have hb (j:ℕ) : ‖w-T.cut (e i*j) w‖≤K/(1+(j:ℝ))*‖v‖ := by
      exact ((originalBoundedColumn T e F m B hB i-
        T.cut (e i*j)*originalBoundedColumn T e F m B hB i).le_of_opNorm_le (hTail j i) v)
    have hsmall (j:ℕ) (hj:N≤j) : K/(1+(j:ℝ))≤δ/2 := by
      have h := (div_le_iff₀ hδ).1 hN
      have hj' : (N:ℝ)≤j := by exact_mod_cast hj
      apply (div_le_iff₀ (by positivity : 0<1+(j:ℝ))).2
      nlinarith only [h,mul_le_mul_of_nonneg_right (show (N:ℝ)≤1+(j:ℝ) by linarith) hδ.le]
    change ‖T.cut (e i*n) w-T.cut (e i*k) w‖≤_
    rw [show T.cut (e i*n) w-T.cut (e i*k) w = (T.cut (e i*n) w-w)+(w-T.cut (e i*k) w) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (T.cut (e i*n) w)]
    exact (add_le_add ((hb n).trans (mul_le_mul_of_nonneg_right (hsmall n hn) (norm_nonneg _)))
      ((hb k).trans (mul_le_mul_of_nonneg_right (hsmall k hk) (norm_nonneg _)))).trans_eq (by ring)

include hp in
theorem actualOriginalRawWindow_native (hB : OriginalColumnBounds T e F) (j k i:ℕ) (v:H) :
    nativeWindowData T e (actualOriginalNativeBlocks T e (fun i=>(hp i).le) F hB.1 hB.2) j k i v =
      actualEnergyWindow T (e i) j (F i (actualRawWindowCore T (e i) k v)) := by
  unfold nativeWindowData actualRawWindowCore
  rw [actualEnergyWindow_eq T (e i) (hp i).le]
  by_cases hj:j=0 <;> by_cases hk:k=0
  all_goals
    simp only [hj,hk,if_true,if_false,or_true,or_false,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,
      LinearMap.sub_apply,LinearMap.zero_apply,sub_zero,add_zero,map_sub,map_zero,actualOriginalNativeBlocks_apply]
  all_goals (push_cast;try simp only [zero_add,map_sub,Submodule.coe_sub,Nat.cast_zero];try abel)

def actualOriginalRowModel_fromRawEq13 (hRaw : ActualRawEq13 T e F d) : OriginalRowModel T e hp F where
  bounds := actualOriginalColumnBounds_fromRawEq13 T e hp F d hRaw
  degree := d
  rows := by
    intro N
    obtain ⟨C,hC,h⟩ := hRaw N
    refine ⟨C,hC,fun j k i=>ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v=>?_ )⟩
    rw [actualOriginalRawWindow_native T e hp F (actualOriginalColumnBounds_fromRawEq13 T e hp F d hRaw)]
    exact h i j k v

#print axioms XuGap.ActualUltraPreHilbert.actualRawEq13_even
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalColumnBounds_fromRawEq13
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalRawWindow_native
end ActualUltraPreHilbert
end XuGap