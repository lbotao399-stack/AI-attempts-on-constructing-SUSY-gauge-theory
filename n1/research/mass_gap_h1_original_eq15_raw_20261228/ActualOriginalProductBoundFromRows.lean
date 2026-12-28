import XuGap.ActualOriginalRowSummation
import Mathlib.Analysis.PSeries
noncomputable section
set_option maxHeartbeats 1000000
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H)

theorem actualEvenWindow_idem (e : ℝ) (j : ℕ) (v : H) :
    actualEvenWindow S e j (actualEvenWindow S e j v)=actualEvenWindow S e j v := by
  unfold actualEvenWindow actualEnergyWindow
  rw [← ContinuousLinearMap.mul_apply,← S.mul (actualEnergyWindowSymbol_bounded _ _) (actualEnergyWindowSymbol_bounded _ _)]
  have h : (fun p=>actualEnergyWindowSymbol e (2*j) p*actualEnergyWindowSymbol e (2*j) p)=actualEnergyWindowSymbol e (2*j) := by
    funext p
    unfold actualEnergyWindowSymbol
    split <;> simp
  rw [h]

theorem actualEvenWindowCore_idem (e : ℝ) (he : 0≤e) (j : ℕ) (v : H) :
    actualEvenWindowCore S e j (actualEvenWindowCore S e j v)=actualEvenWindowCore S e j v := by
  apply Subtype.ext
  simp only [actualEvenWindowCore_apply S e he,actualEvenWindow_idem S]

theorem actualEvenWindow_weightedInput (e : ℝ) (he : 0<e)
    (G : Module.End ℂ S.resolution.smooth) (m n q d : ℕ) {C : ℝ} (hC : 0≤C)
    (v : H)
    (hRow : ∀ k:ℕ,‖actualEvenWindow S e n (G (actualEvenWindowCore S e k v))‖≤
      C*(1+((2*n:ℕ):ℝ)+((2*k:ℕ):ℝ))^d/(1+|((2*n:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^(q+d+2)*‖v‖) :
    (1+((2*n:ℕ):ℝ))^q * ‖actualEvenWindow S e n (G (originalSmoothCut S (e*(2*((m:ℝ)+1))) v))‖≤
      (2^(q+d)*C*(∑ k ∈ Finset.range (m+1),(1+((2*k:ℕ):ℝ))^(q+d)))*‖v‖ := by
  rw [← actualEvenWindowCore_sum S e he.le m v,map_sum,Submodule.coe_sum,map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0≤(1+((2*n:ℕ):ℝ))^q)).trans ?_
  rw [Finset.mul_sum]
  have hR (k:ℕ) : (1+((2*n:ℕ):ℝ))^q*‖actualEvenWindow S e n (G (actualEvenWindowCore S e k v))‖≤
      2^(q+d)*C*(1+((2*k:ℕ):ℝ))^(q+d)*‖v‖ := by
    refine (mul_le_mul_of_nonneg_left (hRow k) (by positivity)).trans ?_
    have hz := mul_le_mul_of_nonneg_right (unit_energy_weight q d (2*n) (2*k)) (by positivity : 0≤C*‖v‖)
    convert hz using 1 <;> ring
  refine (Finset.sum_le_sum (fun k _=>hR k)).trans_eq ?_
  rw [Finset.mul_sum,Finset.sum_mul]

theorem actualOriginalProduct_bound_fromRows
    (e : ℕ→ℝ) (hp : ∀ i,0<e i)
    (F FA G : ℕ→Module.End ℂ S.resolution.smooth)
    (hFA : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(FA i v:H)⟫_ℂ)
    (dF dG : ℕ) {CF CG : ℝ} (hCF : 0≤CF) (hCG : 0≤CG)
    (hF : ∀ i j k (v:H),‖actualEvenWindow S (e i) j (F i (actualEvenWindowCore S (e i) k v))‖≤
      CF*(1+((2*j:ℕ):ℝ)+((2*k:ℕ):ℝ))^dF/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^(dF+2)*‖v‖)
    (hG : ∀ i j k (v:H),‖actualEvenWindow S (e i) j (G i (actualEvenWindowCore S (e i) k v))‖≤
      CG*(1+((2*j:ℕ):ℝ)+((2*k:ℕ):ℝ))^dG/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^(dF+2+dG+2)*‖v‖)
    (m : ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ i (v:H),‖(F i (G i (originalSmoothCut S (e i*(2*((m:ℝ)+1))) v)):H)‖≤C*‖v‖ := by
  let a : ℝ := 4*2^dF*CF
  let b : ℝ := 2^(dF+2+dG)*CG*(∑ k∈Finset.range (m+1),(1+((2*k:ℕ):ℝ))^(dF+2+dG))
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  let c (n:ℕ) : ℝ := a*b/(1+((2*n:ℕ):ℝ))^2
  have hc (n:ℕ) : 0≤c n := by unfold c; positivity
  have hs : Summable c := by
    have h := ((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)).comp_injective
      (show Function.Injective (fun n:ℕ=>1+2*n) from fun a b h=>by change 1+2*a=1+2*b at h; omega)
    convert h.mul_left (a*b) using 1
    funext n
    unfold c
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine ⟨∑' n,c n,tsum_nonneg hc,fun i v=>?_⟩
  let w := originalSmoothCut S (e i*(2*((m:ℝ)+1))) v
  apply actualOriginalProduct_unCut_bound S (e i) (hp i) (F i) (FA i) (G i) (hFA i) v w c hc hs
  intro n
  let z : H := actualEvenWindow S (e i) n (G i w)
  have hEq : actualEvenWindowCore S (e i) n (G i w)=actualEvenWindowCore S (e i) n z := by
    unfold z
    rw [← actualEvenWindowCore_apply S (e i) (hp i).le,actualEvenWindowCore_idem S (e i) (hp i).le]
  rw [hEq]
  have h₁ := actualEvenWindow_wholeColumn S (e i) (hp i) (F i) n z dF hCF
    (fun j=>hF i j n z)
  have h₂ := actualEvenWindow_weightedInput S (e i) (hp i) (G i) m n (dF+2) dG hCG v
    (fun k=>hG i n k v)
  change (1+((2*n:ℕ):ℝ))^(dF+2)*‖z‖≤b*‖v‖ at h₂
  unfold c
  have h₃ := mul_le_mul_of_nonneg_left h₂ ha
  calc
    _ ≤ (a*(1+((2*n:ℕ):ℝ))^dF*‖z‖) := h₁
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : 0<(1+((2*n:ℕ):ℝ))^2)).2
      rw [show a*(1+((2*n:ℕ):ℝ))^dF*‖z‖*(1+((2*n:ℕ):ℝ))^2 =
        a*((1+((2*n:ℕ):ℝ))^(dF+2)*‖z‖) by rw [pow_add];ring]
      exact h₃.trans_eq (by ring)

#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindow_idem
#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindowCore_idem
#print axioms XuGap.ActualUltraPreHilbert.actualEvenWindow_weightedInput
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalProduct_bound_fromRows
end ActualUltraPreHilbert
end XuGap