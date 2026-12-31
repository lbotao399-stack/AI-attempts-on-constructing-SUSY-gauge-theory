import ChargeLimit.EdgePairing

/-! Translation by weak tube directions. The multiplier needs no
strict decay in directions along a face of the joint cone. Its
exponential agrees with the required one near the cone at every
height, including zero. -/
noncomputable section
open Paper Filter Complex
open scoped Topology Real SchwartzMap
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ} {F : Functional k} {w z : ComplexPoints k} {t : ℝ}

def Weak (w : ComplexPoints k) : Prop := Margin (imaginary w) 0

lemma Weak.one (h : Weak w) (ξ : Bundle k) (hξ : ξ ∈ jointCone k) :
    ∀ᶠ x in 𝓝 ξ, cutoff (imaginary w) 0 x = 1 :=
  cutoff_near le_rfl ξ (h ξ hξ)

lemma weak_damping (w : ComplexPoints k) :
    Damped (cutoff (imaginary w) 0) (exponent k w) (2*π*2) 0 := by
  intro x hx
  have hr := cutoff_support le_rfl hx
  rw [exponent_real,zero_mul,sub_zero]
  simp only [zero_mul,add_zero] at hr
  nlinarith [Real.pi_pos]

def slide (F : Functional k) (w : ComplexPoints k) (t : ℝ) : Functional k :=
  F.comp (SchwartzMap.smulLeftCLM ℂ (edgeFactor (cutoff (imaginary w) 0) (exponent k w) t))

lemma slide_apply (F : Functional k) (w : ComplexPoints k) (t : ℝ) (φ : 𝓢(Bundle k,ℂ)) :
    slide F w t φ = F (edgeTest (cutoff (imaginary w) 0) (exponent k w) φ t) := rfl

lemma Restricted.slide (h : Restricted F) (w : ComplexPoints k) (ht : 0 ≤ t) :
    Restricted (Tubes.slide F w t) := by
  intro n g hg φ
  rw [slide_apply]
  let f := edgeTest (cutoff (imaginary w) 0) (exponent k w) φ t
  refine Eq.trans ?_ (h n g hg f)
  congr 1
  ext1 x
  unfold f
  rw [edge_apply (cutoff_growth _ _) (weak_damping w) le_rfl ht,mult_apply,mult_apply,
    edge_apply (cutoff_growth _ _) (weak_damping w) le_rfl ht]
  ring

lemma Weak.edge (hw : Weak w) (h : Restricted F) (φ : 𝓢(Bundle k,ℂ)) :
    Tendsto (fun t => slide F w t φ) (𝓝[>] 0) (𝓝 (F φ)) := by
  have he := (F.continuous.tendsto _).comp
    (edge_limit (cutoff_growth _ _) (weak_damping w) le_rfl φ)
  have heq : slide F w 0 φ = F φ := by
    rw [slide_apply]
    refine h.congr fun ξ hξ => ?_
    filter_upwards [hw.one ξ hξ] with x hx
    rw [edge_apply (cutoff_growth _ _) (weak_damping w) le_rfl le_rfl,
      edgeFactor,hx,smul_apply,zero_smul,exp_zero,one_mul,one_mul]
  rw [← heq]
  exact he

lemma Weak.continuation (hw : Weak w) (h : Restricted F) (ht : 0 ≤ t)
    (hz : z ∈ tube k) (hy : (t:ℂ) • w + z ∈ tube k) :
    Tubes.continuation (slide F w t) z = Tubes.continuation F ((t:ℂ) • w + z) := by
  obtain ⟨φ,hφ⟩ := fits_exists hz
  rw [(h.slide w ht).value hz hφ,slide_apply]
  symm
  apply h.value hy
  intro ξ hξ
  filter_upwards [hw.one ξ hξ,hφ ξ hξ] with x hx hx'
  rw [edge_apply (cutoff_growth _ _) (weak_damping w) le_rfl ht,
    edgeFactor,hx,hx',map_add,map_smul,add_apply,exp_add,smul_apply,smul_apply,
    Complex.real_smul,one_mul]
  rfl

end ChargeLimit.Tubes
