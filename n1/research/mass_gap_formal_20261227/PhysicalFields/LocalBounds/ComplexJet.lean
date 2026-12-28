import LocalBounds.TensorOrbits
/-! Separate the two complex first derivatives at zero by testing
on real lines. This never equips the point-field space with a topology. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

theorem Compose.separate_linear (h : ∀ l : V →ₗ[ℂ] ℂ, l x = l y) : x = y := by
  let b := Module.Free.chooseBasis ℂ V
  apply b.repr.injective
  ext i
  exact h (b.coord i)

theorem Compose.linear_unit {v : V} (hv : v ≠ 0) :
    ∃ l : V →ₗ[ℂ] ℂ, l v = 1 := by
  have ex : ∃ l : V →ₗ[ℂ] ℂ, l v ≠ 0 := by
    by_contra! h
    exact hv (separate_linear fun l => (h l).trans (map_zero l).symm)
  obtain ⟨l,h⟩ := ex
  exact ⟨(l v)⁻¹ • l,inv_mul_cancel₀ h⟩

def Compose.complexJet (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ r : ℂ, HasDerivAt (fun t : ℝ => f (r*t)) (r*a + conj r*b) 0

variable {f g : ℂ → ℂ} {a b c d : ℂ}

theorem Compose.jet_unique (h : complexJet f a b) (k : complexJet f c d) : b = d := by
  have re := (h 1).unique (k 1)
  have im := (h Complex.I).unique (k Complex.I)
  simp only [map_one,one_mul] at re
  rw [Complex.conj_I] at im
  have p : Complex.I * (a-b) = Complex.I * (c-d) := by
    simpa only [mul_add,neg_mul,mul_neg,sub_eq_add_neg] using im
  have hm := mul_left_cancel₀ Complex.I_ne_zero p
  linear_combination re / 2 - hm / 2

theorem Compose.jet_const (c : ℂ) : complexJet (fun _ => c) 0 0 := by
  intro r
  simpa using (hasDerivAt_const (𝕜 := ℝ) (0:ℝ) c)

theorem Compose.jet_holo (h : HasDerivAt f a 0) : complexJet f a 0 := by
  intro r
  have e : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have k : HasDerivAt f a (r * ((0:ℝ):ℂ)) := by simpa
  simpa [Function.comp_def,mul_comm] using
    k.comp (h := fun t : ℝ => r * (t:ℂ)) 0 (e.const_mul r)

theorem Compose.jet_id : complexJet (fun z => z) 1 0 :=
  jet_holo (hasDerivAt_id' (0:ℂ))

theorem Compose.jet_add (h : complexJet f a b) (k : complexJet g c d) :
    complexJet (fun z => f z + g z) (a+c) (b+d) := by
  intro r
  convert (h r).add (k r) using 1
  ring

theorem Compose.jet_mul (h : complexJet f a b) (k : complexJet g c d) :
    complexJet (fun z => f z * g z) (a*g 0+f 0*c) (b*g 0+f 0*d) := by
  intro r
  convert (h r).mul (k r) using 1
  simp only [Complex.ofReal_zero,mul_zero]
  ring

theorem Compose.jet_const_mul (k : ℂ) (h : complexJet f a b) :
    complexJet (fun z => k * f z) (k*a) (k*b) := by
  simpa only [zero_mul,zero_add] using jet_mul (jet_const k) h

theorem Compose.jet_star (h : complexJet f a b) :
    complexJet (fun z => conj (f z)) (conj b) (conj a) := by
  intro r
  have e := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h r)
  simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,map_add,
    map_mul,starRingEnd_self_apply,add_comm] using e

#print axioms XuGap.Compose.separate_linear
#print axioms XuGap.Compose.linear_unit
#print axioms XuGap.Compose.jet_unique
#print axioms XuGap.Compose.jet_const
#print axioms XuGap.Compose.jet_holo
#print axioms XuGap.Compose.jet_id
#print axioms XuGap.Compose.jet_add
#print axioms XuGap.Compose.jet_mul
#print axioms XuGap.Compose.jet_const_mul
#print axioms XuGap.Compose.jet_star
end XuGap
