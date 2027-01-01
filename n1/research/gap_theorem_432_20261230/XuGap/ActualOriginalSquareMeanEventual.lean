import XuGap.ActualOriginalPositiveColumn
import XuGap.ActualOriginalSquareMeasure

noncomputable section

open Filter Topology MeasureTheory

open scoped InnerProductSpace

namespace XuGap

namespace ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)

variable (G₀ : Superalgebra S.resolution.smooth)

variable (p : EnergyCut (G₀.P 0) S.cut)

variable (F G : ℕ→Module.End ℂ S.resolution.smooth)

variable (hFG : ∀ i (u v:S.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)

variable (m : ℕ) (hm : 0< m) (c : ℕ→ℝ) (Y : ℕ→H→L[ℂ] H)

variable (hY : ∀ i v,Y i v=S.cut (e i*m) ((F i*G i-(↑(c i):ℂ) • 1)
    (p.core (mul_nonneg (hp i).le (Nat.cast_nonneg m)) v)))

variable (hNorm : ∀ i,∃ C:ℝ, ∀ v:H, ‖originalUncutColumn S e G m i v‖≤C*‖v‖)

include hFG hY hNorm hp hm in
theorem actualOriginalSquareMean_eventual (hZero : Tendsto c (U:Filter ℕ) (𝓝 0))
    {τ C : ℝ} (hτ : 0<τ) (hC : ∀ i, ‖shellRead actualPositiveFreq τ (S.moving (Y i) (e i*m) (e i)⁻¹)‖≤C*Real.sqrt τ)
    (v : ℕ→H) (hv : ∀ i,S.cut (e i*m) (v i)=v i) :
    ∀ᶠ i in (U:Filter ℕ),
      (∫ z,‖originalUncutColumn S e G m i (S.U ((e i)⁻¹ • (-z)) (v i))‖^2 ∂actualPositiveFrequencyMeasure τ)≤
        ((C+1)*Real.sqrt τ)*‖v i‖^2 := by
  filter_upwards [hZero.eventually (gt_mem_nhds (Real.sqrt_pos.mpr hτ))] with i hi
  have he : 0<e i*(m:ℝ) := mul_pos (hp i) (by exact_mod_cast hm)
  have hEq (z:FourMomentum) :
      (G i (actualUCore S ((e i)⁻¹ • (-z)) (p.core he.le (v i))):H) =
        originalUncutColumn S e G m i (S.U ((e i)⁻¹ • (-z)) (v i)) := by
    have hu : actualUCore S ((e i)⁻¹ • (-z)) (p.core he.le (v i)) =
        originalSmoothCut S (e i*m) (S.U ((e i)⁻¹ • (-z)) (v i)) := by
      apply Subtype.ext
      change S.U ((e i)⁻¹ • (-z)) (S.cut (e i*m) (v i)) =
      S.cut (e i*m) (S.U ((e i)⁻¹ • (-z)) (v i))
      exact DFunLike.congr_fun (S.U_cut _ _).eq _
    rw [hu]
    rfl
  have hCont : Continuous (fun z:FourMomentum=>‖(G i (actualUCore S ((e i)⁻¹ • (-z)) (p.core he.le (v i))):H)‖^2) := by
    obtain ⟨C',hC'⟩ := hNorm i
    let A := originalUncutColumn S e G m i
    let Q := A.mkContinuous C' hC'
    simp_rw [hEq,show ∀ z:FourMomentum,originalUncutColumn S e G m i (S.U ((e i)⁻¹ • (-z)) (v i)) =
      Q (S.U ((e i)⁻¹ • (-z)) (v i)) from fun _=>rfl]
    have hn : Continuous (fun z : FourMomentum => (e i)⁻¹ • (-z)) :=
      (continuous_neg : Continuous (fun z : FourMomentum => -z)).const_smul (e i)⁻¹
    exact (Q.continuous.comp ((S.U_strong (v i)).comp hn)).norm.pow 2
  have h := actualOriginalSquare_measure_bound S G₀ p he (F i) (G i) (hFG i) (c i) (Y i) (hY i)
    (v i) (hv i) τ hCont (C*Real.sqrt τ) (hC i)
  simp_rw [hEq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [add_mul,one_mul]
  exact add_le_add_right hi.le _

end ActualUltraPreHilbert

end XuGap
