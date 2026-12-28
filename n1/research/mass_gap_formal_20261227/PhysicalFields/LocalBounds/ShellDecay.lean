import XuGap.EqualTime

/-!
# A shell estimate independent of the exterior energy exponent

The rapid error has one input seminorm for all powers of decay.
After fixing it, take one more power than that index. The support
condition n ≤ K pays for every input power, leaving K to spare.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 5500
variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

def Compose.shellDecay (E : P → EnergyPieces D H) (A : P → ℝ → Module.End ℂ D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w n (a : EnergyInput (E w) n)
    (K : ℝ), 1 ≤ K → (n:ℝ) ≤ K → ∀ v,
      K * ‖(E w).read n (A w K (a.includeBand v))‖ ≤ C * ‖v‖

open Compose

theorem Compose.rapid_shell (h : RapidCost E A) : shellDecay E A := by
  obtain ⟨q,hq⟩ := h 2
  obtain ⟨C,hc,ha⟩ := hq (q+1)
  refine ⟨2*C*2^q,by positivity,?_⟩
  intro w n a K hk hn v
  have hp := zero_lt_one.trans_le hk
  have hs : K^(q+1) * ‖(E w).read n (A w K (a.includeBand v))‖ ≤
      2*C * (1+(n:ℝ))^q * ‖v‖ := by
    refine (mul_le_mul_of_nonneg_left ((E w).read_bound n _) (pow_nonneg hp.le _)).trans ?_
    rw [mul_left_comm,mul_assoc (2:ℝ) C,mul_assoc (2:ℝ),mul_assoc C]
    exact mul_le_mul_of_nonneg_left ((ha w K hk _).trans
      (mul_le_mul_of_nonneg_left (a.bound q v) hc)) (by norm_num)
  apply le_of_mul_le_mul_left _ (pow_pos hp q)
  rw [← mul_assoc,← pow_succ]
  refine hs.trans ?_
  have hK := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(n:ℝ))
    (by linarith : 1+(n:ℝ) ≤ 2*K) q
  rw [mul_pow] at hK
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK
    (by positivity : 0 ≤ 2*C)) (norm_nonneg v)).trans_eq (by ring)

theorem Compose.add_shell (ha : shellDecay E A) (hb : shellDecay E B) :
    shellDecay E (A+B) := by
  obtain ⟨C,hc,ha⟩ := ha
  obtain ⟨M,hm,hb⟩ := hb
  refine ⟨C+M,add_nonneg hc hm,?_⟩
  intro w n a K hk hn v
  rw [Pi.add_apply,Pi.add_apply,LinearMap.add_apply,map_add,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (zero_le_one.trans hk)).trans ?_
  rw [mul_add]
  exact add_le_add (ha w n a K hk hn v) (hb w n a K hk hn v)

theorem Compose.same_shell (hb : shellDecay E B) (h : ∀ w n (a : EnergyInput (E w) n)
    (K : ℝ), 1 ≤ K → (n:ℝ) ≤ K → ∀ v,
      ‖(E w).read n (A w K (a.includeBand v))‖ = ‖(E w).read n (B w K (a.includeBand v))‖) :
    shellDecay E A := by
  obtain ⟨C,hc,hb⟩ := hb
  refine ⟨C,hc,?_⟩
  intro w n a K hk hn v
  rw [h w n a K hk hn v]
  exact hb w n a K hk hn v

theorem Compose.restore_shell (h : shellDecay E F) (ha : WindowCost E A F) : shellDecay E A := by
  have hb := add_shell (rapid_shell ha.error) h
  rwa [sub_add_cancel] at hb

theorem Compose.local_shell (h : shellDecay E A) (ha : WindowCost E A F) : shellDecay E F := by
  have hb := add_shell (rapid_shell ha.error.neg) h
  rwa [neg_sub,sub_add_cancel] at hb

theorem Compose.killed_shell (E : P → EnergyPieces D H)
    (h : ∀ w n (a : EnergyInput (E w) n) (K : ℝ), 1 ≤ K → (n:ℝ) ≤ K → ∀ v,
      (E w).read n (A w K (a.includeBand v)) = 0) : shellDecay E A := by
  refine ⟨0,le_rfl,?_⟩
  intro w n a K hk hn v
  rw [h w n a K hk hn v,norm_zero,mul_zero,zero_mul]

#print axioms XuGap.Compose.rapid_shell
#print axioms XuGap.Compose.add_shell
#print axioms XuGap.Compose.same_shell
#print axioms XuGap.Compose.restore_shell
#print axioms XuGap.Compose.local_shell
#print axioms XuGap.Compose.killed_shell
end XuGap
