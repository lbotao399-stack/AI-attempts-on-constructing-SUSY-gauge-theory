import XuGap.ActualNativeConeApproxFromWindows
import Mathlib.Analysis.PSeries
noncomputable section
open Set Filter Topology
open scoped SchwartzMap FourierTransform
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0≤e n)
    (hp : ∀ i, 0<e i)
variable (B : 𝓢(Momentum,ℂ) → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
variable (hCov : ∀ z f l m i, (B (actualShift z f)).data l m i*S.U ((e i)⁻¹ • z)=
    S.U ((e i)⁻¹ • z)*(B f).data l m i)

include ha hs hCov in
theorem nativeTestColumn_actualConeApprox_from13 (P : 𝓢(Momentum,ℂ) → ℝ)
    (hP : Continuous P) (hP0 : P 0=0)
    (hPnonneg : ∀ f, 0≤P f) (m : ℕ)
    (hCost : ∀ f j i, ‖nativeWindowData S e (B f) j 0 i‖≤P f*(1+(j:ℝ))^m/(1+|(j:ℝ)|)^(m+2))
    (hWindow : ∀ (f : 𝓢(Momentum,ℂ)) (K : Set ℝ), IsCompact K →
      Function.support (𝓕 ⇑f) ⊆ actualTimeProjection ⁻¹' K →
      ∃ J : ℕ, ∀ j≥J+1, ∀ i, nativeWindowData S e (B f) j 0 i=0)
    (p : 𝓢(Momentum,ℂ) → ℕ)
    (hRows : ∀ f : 𝓢(Momentum,ℂ), ∀ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ j k i,
      ‖nativeWindowData S e (B f) j k i‖ ≤ C*(1+(j:ℝ)+k)^(p f)/(1+|(j:ℝ)-k|)^N)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=(x:Hilbert U S e he))
    (η : ℝ) (hη : 0<η) (g : 𝓢(Momentum,ℂ)) (ε : ℝ) (hε : 0<ε) :
    ∃ f : 𝓢(Momentum,ℂ), tsupport ⇑f ⊆
      {x : Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<η} ∧
      ‖(nativeFieldAct U S e he hp (B g) (p g) (hRows g) x:Hilbert U S e he)-
        nativeFieldAct U S e he hp (B f) (p f) (hRows f) x‖<ε := by
  let a : ℕ → ℝ := fun j => 1/(1+(j:ℝ))^2
  have ha' : ∀ j, 0≤a j := fun j => by dsimp [a]; positivity
  have hasum : Summable a := by
    simpa [a,add_comm] using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.mpr (show 1<(2:ℕ) from by decide))
  have hCost' (f : 𝓢(Momentum,ℂ)) (j i : ℕ) :
      ‖nativeWindowData S e (B f) j 0 i‖≤P f*a j := by
    apply (hCost f j i).trans_eq
    rw [abs_of_nonneg (Nat.cast_nonneg j),pow_add]
    dsimp [a]
    have hpos : (1+(j:ℝ))^m≠0 := by positivity
    field_simp
    rw [mul_assoc]
  exact nativeTestColumn_actualConeApprox_fromWindows U S e he hp B ha hs hCov P hP hP0 hPnonneg
    a ha' hasum hCost' hWindow p hRows x hx η hη g ε hε

#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_actualConeApprox_from13
end ActualUltraPreHilbert
end XuGap
