import LocalBounds.RotationRepresentation
import LocalBounds.Common

/-!
The simple ground state fixes a line. Translation covariance and
elementary identities in SL(2,ℂ) fix its phase as well.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
open Continuum (Generators)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {ν : Measure X} {S : Spectral.Model H ν}
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}

def Compose.spinUpper (z : ℂ) : SL2 :=
  ⟨!![1,z;0,1],by simp [Matrix.det_fin_two]⟩

def Compose.spinLower (z : ℂ) : SL2 :=
  ⟨!![1,0;z,1],by simp [Matrix.det_fin_two]⟩

theorem Compose.spin_exchange (z : ℂ) :
    (∃ d u : SL2, d * u = spinUpper z * (u * d)) ∧
    (∃ d u : SL2, d * u = spinLower z * (u * d)) := by
  constructor
  · let d : SL2 := ⟨!![2,0;0,1/2],by norm_num [Matrix.det_fin_two]⟩
    refine ⟨d,spinUpper (z/3),?_⟩
    apply Subtype.ext
    change (d * spinUpper (z/3) : SL2).val = _
    simp only [SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d,spinUpper,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  · let d : SL2 := ⟨!![1/2,0;0,2],by norm_num [Matrix.det_fin_two]⟩
    refine ⟨d,spinLower (z/3),?_⟩
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d,spinLower,Matrix.mul_apply,Fin.sum_univ_two]
    ring

theorem Compose.spin_eliminate (u : SL2) (h : (u : Mat2) 1 0 ≠ 0) :
    ∃ x y z, u = spinUpper x * spinLower y * spinUpper z := by
  let a := (u : Mat2) 0 0
  let b := (u : Mat2) 0 1
  let c := (u : Mat2) 1 0
  let d := (u : Mat2) 1 1
  have hd : a * d - b * c = 1 := by
    have e : (u : Mat2).det = 1 := u.property
    rw [Matrix.det_fin_two] at e
    exact e
  have hc : c ≠ 0 := h
  refine ⟨(a-1)/c,c,(d-1)/c,?_⟩
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinUpper,spinLower,Matrix.mul_apply,Fin.sum_univ_two]
  · change a = _
    field_simp
  · change b = _
    field_simp
    linear_combination -hd
  · rfl
  · change d = _
    field_simp

theorem Compose.spin_vacuum (g : Generators m) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (h : SL2) : T h s.Ω = (s.Ω:H) := by
  have line (a : SL2) : ∃ c : ℂ, c • (s.Ω:H) = T a s.Ω := by
    apply Submodule.mem_span_singleton.mp
    exact invariant_unique g _ (fun x => by rw [motion,ground_fixed g])
  have comm (a b : SL2) : T a (T b s.Ω) = T b (T a s.Ω) := by
    obtain ⟨x,hx⟩ := line a
    obtain ⟨y,hy⟩ := line b
    rw [← hx,← hy,map_smul,map_smul,← hx,← hy,smul_comm]
  have elementary (a : SL2) (ex : ∃ d u : SL2, d*u = a*(u*d)) : T a s.Ω = (s.Ω:H) := by
    obtain ⟨d,u,he⟩ := ex
    apply (T (u*d)).injective
    rw [comm,← mul,← he,mul,mul,comm]
  have up (z) := elementary (spinUpper z) (spin_exchange z).1
  have dn (z) := elementary (spinLower z) (spin_exchange z).2
  have nonzero (a : SL2) (ha : (a : Mat2) 1 0 ≠ 0) : T a s.Ω = (s.Ω:H) := by
    obtain ⟨x,y,z,rfl⟩ := spin_eliminate a ha
    rw [mul,up,mul,dn,up]
  by_cases h₀ : (h : Mat2) 1 0 = 0
  · have ha : (h : Mat2) 0 0 ≠ 0 := by
      have e : (h : Mat2).det = 1 := h.property
      intro hz
      rw [Matrix.det_fin_two,hz,h₀] at e
      norm_num at e
    have hp : ((spinLower 1 * h : SL2) : Mat2) 1 0 ≠ 0 := by
      rw [SpecialLinearGroup.coe_mul]
      simpa [spinLower,Matrix.mul_apply,Fin.sum_univ_two,h₀] using ha
    apply (T (spinLower 1)).injective
    rw [← mul,nonzero _ hp,dn]
  · exact nonzero h h₀

#print axioms XuGap.Compose.spin_exchange
#print axioms XuGap.Compose.spin_eliminate
#print axioms XuGap.Compose.spin_vacuum
end XuGap
