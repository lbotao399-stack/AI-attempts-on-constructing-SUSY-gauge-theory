import XuGap.NearbyWindows
import XuGap.OriginalProfileSum

/-!
# A family of four-mode references and the common yield on its ball

No choice of eigenvectors enters the neighbourhood definition.
The scale of the Pfaffian is a lower bound on references only.
-/

noncomputable section
open Matrix Module Finset
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D E : CBlock (FullSlot n)} {I : Type}
    {B : I → Finset (BoxSite n)} {C κ p θ : ℝ}

structure quartetReference (D : CBlock (FullSlot n)) (B : I → Finset (BoxSite n))
    (C κ p : ℝ) : Prop where
  overlap : chargedOverlap D
  minus : minusFloor D C
  modes : pureQuartet D
  windows : readsWindows D B κ
  pf : ∃ K, plusKernel D K ∧ p ≤ reducedPf D K

theorem fourTrials.reference {A : trialMap n} {s ε q : ℝ} (a : fourTrials D A s ε)
    (m : minusFloor D C) (h : chargedOverlap D) (hn : Even n) (hc : 0 < C)
    (hs : (1+2*C)*ε < s) (hd : -5 < (spinGrade n * D).trace.re)
    (hq : ∀ i z, ‖windowRead (B i) (A z)‖ ≤ q * ‖z‖)
    (hk : 0 ≤ κ) (hm : q + (1+2*C)*ε ≤ κ * (s-(1+2*C)*ε)) :
    quartetReference D B C κ (C⁻¹^(6*n^4)) := by
  obtain ⟨K,k⟩ := plusKernel_exists (m.pure h)
  have he := congrArg Complex.re (k.trace_index h)
  rw [Complex.natCast_re,Complex.neg_re] at he
  have hl : finrank ℂ (LinearMap.ker D.mulVecLin) < 5 := by
    exact_mod_cast (show (finrank ℂ (LinearMap.ker D.mulVecLin) : ℝ) < 5 by linarith)
  have ht : finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4 := by omega
  exact ⟨h,m,a.pure m h hs ht,a.reads m h hs ht hq hk hm, K,k,m.pf_floor k h hn hc⟩

def windowBound (C κ θ : ℝ) := κ+(1+2*C)*θ

def quartetYield (n : ℕ) (C κ p θ : ℝ) :=
  2*(1-2*(windowBound C κ θ)^2) * ((1-C*θ)^(6*n^4) * p)

theorem quartetReference.lower (a : quartetReference D B C κ p)
    (g : chargedOverlap E) (hn : Even n) (hk : 0 ≤ κ) (ht : θ < 1) (hc : C*θ < 1)
    (hw : 2*(windowBound C κ θ)^2 ≤ 1) (he : ‖D-E‖ ≤ θ)
    [Fintype I] [DecidableEq I] {bad : I → Finset I}
    {f : I → BoxSite n → ℝ} (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (hb : CoversDiscarded bad B f) :
    quartetYield n C κ p θ ≤ retainedValue bad f E := by
  obtain ⟨K,k,hp⟩ := a.pf
  have d := a.modes.near a.minus a.overlap g he ht hc
  obtain ⟨L,l⟩ := d.projection
  have hm := a.minus.pf_near k a.overlap l g hn he hc.le
  have hw' := a.windows.near hk a.minus a.overlap he
  have hr := (mul_le_mul_of_nonneg_left hp
    (pow_nonneg (sub_nonneg.mpr hc.le) (6*n^4))).trans hm
  apply (mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sub_nonneg.mpr hw))).trans
  obtain ⟨hu,hv,hx,hy,_⟩ := l.coarse_exact g d.1 hf
  rw [retainedValue,l.partition_response g hn d.1 hf hs]
  apply mul_le_mul_of_nonneg_right _ (l.reduced_pos g hn).le
  apply retained_local_lower hu hv hx (fun i => (hy i).le)
  intro i
  exact (hf.window hb (l.site_frame g d.1).positive i).trans (l.window_le g d.1 _ (hw' i))

end XuGap

#print axioms XuGap.fourTrials.reference
#print axioms XuGap.quartetReference.lower
