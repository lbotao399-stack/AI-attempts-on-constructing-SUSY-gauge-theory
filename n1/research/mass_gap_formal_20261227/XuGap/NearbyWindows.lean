import XuGap.MinusBall
import XuGap.ShiftedStability
import XuGap.TrialWindows

/-!
# Transport an exact quartet and its spatial tests

The reference needs the trial check only once. Nearby kernels
are compared by projecting into that reference, and their dimension
is fixed by the shifted projection.
-/

noncomputable section
open Matrix Module Finset
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D E K : CBlock (FullSlot n)}
    {C θ κ : ℝ} {I : Type} {B : I → Finset (BoxSite n)}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem plusKernel.contracts (k : plusKernel D K) (v : SpinSpace (FullSlot n)) :
    ‖opB K v‖ ≤ ‖v‖ := by
  have he := CStarRing.norm_star_mul_self (x := K)
  rw [k.self,k.square] at he
  have hv := (opB K).le_opNorm v
  rw [← Matrix.cstar_norm_def] at hv
  exact hv.trans (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith only [he]))

def readsWindows (D : CBlock (FullSlot n)) (B : I → Finset (BoxSite n)) (κ : ℝ) : Prop :=
  ∀ i v, opB D v = 0 → ‖windowRead (B i) v‖ ≤ κ * ‖v‖

theorem fourTrials.reads {A : trialMap n} {s ε q : ℝ} (a : fourTrials D A s ε)
    (m : minusFloor D C) (h : chargedOverlap D) (hs : (1+2*C)*ε < s)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4)
    (hq : ∀ i z, ‖windowRead (B i) (A z)‖ ≤ q * ‖z‖)
    (hk : 0 ≤ κ) (hm : q + (1+2*C)*ε ≤ κ * (s-(1+2*C)*ε)) :
    readsWindows D B κ :=
  fun i => a.detector m h hs hd (windowRead (B i)) (windowRead_contract _) (hq i) hk hm

theorem readsWindows.near (a : readsWindows D B κ) (hk : 0 ≤ κ)
    (m : minusFloor D C) (h : chargedOverlap D) (he : ‖D-E‖ ≤ θ) :
    readsWindows E B (κ+(1+2*C)*θ) := by
  obtain ⟨K,k⟩ := plusKernel_exists (m.pure h)
  intro i v hv
  have hh := norm_from_difference he v
  rw [hv,norm_zero,zero_add] at hh
  have hz : opB D (opB K v) = 0 := by
    rw [← ContinuousLinearMap.mul_apply,← map_mul,k.null,map_zero]
    rfl
  let T := windowRead (B i)
  have ht := norm_add_le (T (opB K v)) (T (v - opB K v))
  rw [← map_add,add_comm,sub_add_cancel] at ht
  rw [add_mul,mul_assoc]
  exact ht.trans (add_le_add ((a i _ hz).trans
    (mul_le_mul_of_nonneg_left (k.contracts v) hk))
    ((windowRead_contract _ _).trans ((m.distance h k v).trans
      (mul_le_mul_of_nonneg_left hh (by linarith only [m.nonneg])))))

theorem pureQuartet.near (d : pureQuartet D) (m : minusFloor D C)
    (h : chargedOverlap D) (g : chargedOverlap E) (he : ‖D-E‖ ≤ θ)
    (ht : θ < 1) (hc : C*θ < 1) : pureQuartet E := by
  obtain ⟨K,k⟩ := d.projection
  have hp := (m.near he hc).pure g
  obtain ⟨L,l⟩ := plusKernel_exists hp
  exact ⟨(k.rank_stable h l g (he.trans_lt ht)).symm.trans d.1,hp⟩

end XuGap

#print axioms XuGap.plusKernel.contracts
#print axioms XuGap.fourTrials.reads
#print axioms XuGap.readsWindows.near
#print axioms XuGap.pureQuartet.near
