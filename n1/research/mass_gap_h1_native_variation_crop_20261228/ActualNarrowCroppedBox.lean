import XuGap.ActualSupportedWavePlateau
import XuGap.ActualCroppedBandGrid
import XuGap.RestSpace
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {A:Momentum→Spatial→Y}
theorem BoostOrbit.insert_actual_support {E:ℝ} (w:BoostOrbit E A)
    {τ:ℝ} (_ht:0<τ) {g:𝓢(Momentum,ℂ)} {b:Fin 3→ℝ} (hb:∀ i,0<b i)
    (hs:∀ᶠ n in atTop,∀ i,i<w.waves.size n→w.waves.coeff n i≠0→g (τ⁻¹ • w.waves.freq n i)≠0→
      ∀ j, |boostSpace E (w.axes (w.waves.freq n i)) j|≤b j):
    shellRead g τ (fun x=>A x 0)=shellRead g τ (fun x=>∫ y,boxKernel spatialKernel b 0 y • A x y):=by
  refine w.waves.plateau_eventually_support (φ:=fun x k=>offsetPhase k (shellShift τ x))
    (ψ:=fun y k=>spatialPhase (boostSpace E (w.axes k)) y)
    (inverseKernel g).integrable (boxKernel_integrable spatialKernel hb 0).1 0
    (fun k=>(offsetPhase_smooth k).continuous.comp (shellShift_cont τ))
    (fun k=>spatialPhase_cont _) (fun k x=>by simp [offsetPhase,Complex.norm_exp])
    (fun k y=>spatialPhase_norm _ _) (fun k=>by simp [spatialPhase])
    (fun n x y=>w.bounded n _ y) (fun x y=>w.limit _ y) ?_
  filter_upwards [hs] with n hn
  intro i hi hc htest
  rw [shellShift_phase] at htest
  rw [boxKernel_phase hb,boxFrequency_plateau hb]
  intro j
  simpa only [PiLp.zero_apply,sub_zero] using hn i hi hc htest j

def actualNarrowWidths (δ t:ℝ):Fin 3→ℝ:=![min (2*δ) t,min (2*δ) t,t]
theorem actualNarrowWidths_pos {δ t:ℝ} (hd:0<δ) (ht:0<t):
    ∀ i,0<actualNarrowWidths δ t i:=by
  intro i
  fin_cases i
  · exact lt_min (by positivity) ht
  · exact lt_min (by positivity) ht
  · exact ht

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H) {E:ℝ} (b:BandGrid E) (hE:0≤E)
  {f:FourMomentum→ℂ} (hf:BoundedSymbol f) (Y0:H→L[ℂ] H)
  {δ:ℝ} (hd:0<δ)
include b hE hf hd in
theorem actualCroppedBand_box (R:ℝ) (hR:0<R) (τ:ℝ) (ht:0<τ)
    (g:𝓢(Momentum,ℂ)) (hg:∀ k,g k≠0→‖k‖≤R)
    (hF:∀ p q:FourMomentum,‖p.2‖≤p.1→p.1≤E→f p≠0→
      ‖q.2‖≤q.1→q.1≤E→f q≠0→
      |(jointVector p-jointVector q) 1|≤δ ∧ |(jointVector p-jointVector q) 2|≤δ):
    shellRead g τ (S.moving (S.read f*Y0*S.read f) E 1)=
      shellRead g τ (fun x=>∫ y,boxKernel spatialKernel (actualNarrowWidths δ (R*τ)) 0 y •
        S.moving (S.read f*Y0*S.read f) E 1 (x+spaceVector y)):=by
  let W:=b.transfer (r:=1) S (S.read f*Y0*S.read f) hE (by norm_num:0≤(1:ℝ))
  let w:=restTransfer W.waves W.M W.bounded W.limit
  have hin:=w.insert_actual_support ht (g:=g) (actualNarrowWidths_pos hd (mul_pos hR ht)) ?_
  · simpa only [map_zero,add_zero] using hin
  · have hsmall:∀ᶠ n:ℕ in atTop,4/(1+(n:ℝ))≤δ:=by
      obtain ⟨N,hN⟩:=exists_nat_ge (4/δ)
      filter_upwards [eventually_ge_atTop N] with n hn
      apply (div_le_iff₀ (by positivity)).2
      have hh:4≤δ*(N:ℝ):=by
        have h:4≤(N:ℝ)*δ:=(div_le_iff₀ hd).1 hN
        linarith
      nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ)≤n by exact_mod_cast hn) hd.le]
    filter_upwards [hsmall] with n hn
    intro i hi hc htest j
    let k:=w.waves.freq n i
    have hk:‖k‖≤R*τ:=by
      have h:=hg _ htest
      change ‖τ⁻¹ • k‖≤R at h
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_eq_div,div_le_iff₀ ht] at h
      exact h
    have hfull:=boost_box zero_lt_one le_rfl hk
    obtain ⟨p,q,hp,hpE,hpf,hq,hqE,hqf,hpq⟩:=
      actualBandGrid_cropped_wave S b hf Y0 n i hc
    have hdiff (j:Fin 4): |(k-(jointVector p-jointVector q)) j|≤δ:=by
      rw [←Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans (hpq.trans hn)
    have hspan:=hF p q hp hpE hpf hq hqE hqf
    have h1:|k 1|≤2*δ:=by
      have h:=abs_add_le ((k-(jointVector p-jointVector q)) 1) ((jointVector p-jointVector q) 1)
      have hh:=h.trans (add_le_add (hdiff 1) hspan.1)
      rw [PiLp.sub_apply,sub_add_cancel] at hh
      linarith
    have h2:|k 2|≤2*δ:=by
      have h:=abs_add_le ((k-(jointVector p-jointVector q)) 2) ((jointVector p-jointVector q) 2)
      have hh:=h.trans (add_le_add (hdiff 2) hspan.2)
      rw [PiLp.sub_apply,sub_add_cancel] at hh
      linarith
    change |boostSpace 1 k j|≤actualNarrowWidths δ (R*τ) j
    fin_cases j
    · exact le_min h1 (hfull 0)
    · exact le_min h2 (hfull 1)
    · simpa [boostWidths,actualNarrowWidths] using hfull 2

#print axioms XuGap.BoostOrbit.insert_actual_support
#print axioms XuGap.actualNarrowWidths_pos
#print axioms XuGap.actualCroppedBand_box
end XuGap
