import LocalBounds.OrbitJet
import LocalBounds.ComplexAxis
/-! The diagonal and two unipotent curves in SL(2,C).
Their dotted tangents transform by the conjugate adjoint action. -/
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

def Compose.tangentH : Mat2 := !![1,0;0,-1]
def Compose.tangentE : Mat2 := !![0,1;0,0]
def Compose.tangentF : Mat2 := !![0,0;1,0]

def Compose.curveH (u : ℂ) := complexAxis (2*u)
def Compose.curveE (u : ℂ) : SL2 := ⟨!![1,u;0,1],by simp [Matrix.det_fin_two]⟩
def Compose.curveF (u : ℂ) : SL2 := ⟨!![1,0;u,1],by simp [Matrix.det_fin_two]⟩

theorem Compose.curve_h_tangent : dottedTangent curveH tangentH := by
  refine ⟨by rw [curveH,mul_zero,complex_axis_zero],?_⟩
  intro i j
  have a : complexJet (fun u => Complex.exp u) 1 0 :=
    jet_holo (by simpa using (Complex.hasDerivAt_exp (0:ℂ)))
  have b : complexJet (fun u => Complex.exp (-u)) (-1) 0 :=
    jet_holo (by simpa using (hasDerivAt_id' (0:ℂ)).neg.cexp)
  fin_cases i <;> fin_cases j <;>
    simp [curveH,complexAxis,tangentH,mul_div_cancel_left₀] <;>
    first | exact a | exact b | exact jet_const _

theorem Compose.curve_e_tangent : dottedTangent curveE tangentE := by
  refine ⟨?_,?_⟩
  · apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [curveE,Matrix.one_apply]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [curveE,tangentE] <;>
    first | exact jet_id | exact jet_const _

theorem Compose.curve_f_tangent : dottedTangent curveF tangentF := by
  refine ⟨?_,?_⟩
  · apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [curveF,Matrix.one_apply]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [curveF,tangentF] <;>
    first | exact jet_id | exact jet_const _

def Compose.dottedMatrix (r : SL2) : Mat2 := fun i j => conj ((r:Mat2) i j)

def Compose.dottedAd (r : SL2) (X : Mat2) : Mat2 :=
  dottedMatrix r * X * dottedMatrix r⁻¹

theorem Compose.jet_mul_const {f : ℂ → ℂ} {a b : ℂ}
    (h : complexJet f a b) (c : ℂ) : complexJet (fun u => f u*c) (a*c) (b*c) := by
  simpa only [mul_zero,add_zero] using jet_mul h (jet_const c)

theorem Compose.conjugate_tangent (h : dottedTangent P X) (r : SL2) :
    dottedTangent (fun u => r * P u * r⁻¹) (dottedAd r X) := by
  refine ⟨by simp [h.1],?_⟩
  intro i j
  have m (k : Fin 2) : complexJet (fun u => ((r:Mat2) * (P u : Mat2)) i k)
      (conj ((dottedMatrix r * X) i k)) 0 := by
    simpa only [Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul,dottedMatrix,
      starRingEnd_self_apply,mul_zero,add_zero] using
      jet_add (jet_const_mul ((r:Mat2) i 0) (h.2 0 k)) (jet_const_mul ((r:Mat2) i 1) (h.2 1 k))
  simpa only [Matrix.SpecialLinearGroup.coe_mul,dottedAd,Matrix.mul_apply,Fin.sum_univ_two,
    dottedMatrix,map_add,map_mul,starRingEnd_self_apply,zero_mul,add_zero] using
    jet_add (jet_mul_const (m 0) (((r⁻¹:SL2):Mat2) 0 j)) (jet_mul_const (m 1) (((r⁻¹:SL2):Mat2) 1 j))

#print axioms XuGap.Compose.curve_h_tangent
#print axioms XuGap.Compose.curve_e_tangent
#print axioms XuGap.Compose.curve_f_tangent
#print axioms XuGap.Compose.jet_mul_const
#print axioms XuGap.Compose.conjugate_tangent
end XuGap
