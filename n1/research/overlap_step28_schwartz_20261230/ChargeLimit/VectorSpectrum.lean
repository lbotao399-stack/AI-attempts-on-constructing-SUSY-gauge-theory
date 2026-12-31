import ChargeLimit.WordDistribution
import ChargeLimit.InvariantVectors

/-! Joint spectral support for a translation-invariant bra.
At a nonempty prefix first take the bra in the common domain.
Pass to arbitrary bras on the fixed joint test, after integration.
At the empty prefix use translation invariance directly. -/
noncomputable section
open Paper Filter MeasureTheory Complex FourierTransform
open scoped FourierTransform SchwartzMap InnerProductSpace
namespace ChargeLimit.Wedge
open Physical Ordered GNS Tubes Spectral
variable {T : QuantumTheory} (W : SectorBase T) {k n : ℕ}

lemma reading_shift (x : Vacua.Fixed W) (w : Word) (a : X) :
    reading W x (joined a [] w) = reading W x w := by
  have he := Realization.move (kinBase W) a 1 (ket w)
  rw [motion_shift,Realization.evaluation_ket,Realization.evaluation_ket] at he
  rw [reading,reading,joined,List.nil_append,he]
  exact (congrArg (fun y : T.H => ⟪y,T.poincare a 1 (vec (kinBase W) w)⟫_ℂ)
    (x.property a).symm).trans ((T.poincare a 1).inner_map_map _ _)

def testBra (x : T.domain) (u : Word) : T.H →L[ℂ] ℂ :=
  innerSL ℂ (reverseProduct T u x:T.H)

lemma testBra_joined (x : T.domain) (u v : Word) (a : X) :
    testBra x u ((translations W).U a (vec (kinBase W) v)) = reading W x (joined a u v) := by
  have he := Realization.move (kinBase W) a 1 (ket v)
  rw [motion_shift,Realization.evaluation_ket,Realization.evaluation_ket] at he
  rw [reading,joined,vec,vec,product_append]
  change ⟪(reverseProduct T u x:T.H),T.poincare a 1 (vec (kinBase W) v)⟫_ℂ = _
  rw [← he]
  exact product_adj (kinBase W) u x _

lemma prefix_zero (hs : SpectrumCondition T) (hn : n ≠ 0) (x : T.domain)
    (u v : Word) (g : Test) (hg : ∀ p ∈ allowed n, g p = 0) :
    (∫ a, (𝓕 g : Test) a * reading W x (joined a u v)) = 0 := by
  have hf : 𝓕 g ∈ outside := by
    intro p ht hp
    rw [fourier_phase]
    exact hg _ (freq_allowed hn ht hp)
  have ha := (testBra x u).integral_comp_comm
    ((translations W).integrable (𝓕 g) (vec (kinBase W) v))
  simp only [map_smul,smul_eq_mul,testBra_joined] at ha
  rw [ha]
  change testBra x u (∫ a, (𝓕 g : Test) a • T.poincare a 1 (vec (kinBase W) v)) = 0
  rw [hs (𝓕 g) hf,map_zero]

theorem transform_support (hs : SpectrumCondition T) (x : Vacua.Fixed W)
    (l : Fin k → Paper.Field) : Restricted (transform W x l) := by
  intro n g hg
  let A := (transform W x l).comp (multiplier (tailSum k n) g)
  let J : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) := fourierInvCLM ℂ _
  have hz : A.comp J = 0 := by
    apply functional_ext
    intro f P _ hp
    obtain ⟨u,v,h0,hv⟩ := split_later l f n
    let q := multiplier (tailSum k n) g (𝓕⁻ P)
    have he (y : T.H) : transform W y l q =
        ∫ a, (𝓕 g : Test) a * reading W y (joined a u v) := by
      have h := (integrate_waves (transform W y l) (𝓕⁻ P) (𝓕 g)
        (tailSum k n) (Tubes.diagonal k n) (dual_pair n)).2
      rw [fourierInv_fourier_eq] at h
      simp_rw [fun a => transform_modulated W l y n a f P hp,hv] at h
      exact h.symm
    change transform W x l q = 0
    by_cases hn : n = 0
    · have ht := fourier_phase g 0
      simp only [Pi.zero_apply,lorentzForm,mul_zero,zero_mul,Finset.sum_const_zero,ofReal_zero,
        exp_zero,one_mul] at ht
      have hf : freq 0 = 0 := by ext; simp [freq]
      rw [hf,hg _ (zero_allowed n)] at ht
      simp_rw [he,h0 hn,reading_shift W,integral_mul_const,ht,zero_mul]
    have hk : kernel W l (𝓕 q) = 0 := by
      apply (domain_dense W).eq_of_inner_right ℂ
      intro y hy
      rw [inner_zero_right,← transform_eq W,he]
      exact prefix_zero W hs hn ⟨y,hy⟩ u v g hg
    rw [transform_eq W,hk,inner_zero_right]
  intro φ
  have he : A (𝓕⁻ (𝓕 φ)) = 0 := DFunLike.congr_fun hz (𝓕 φ)
  rw [fourierInv_fourier_eq] at he
  exact he

end ChargeLimit.Wedge
