import LocalBounds.FieldBoost
import LocalBounds.RotatedFields
/-! A single finite tensor expansion before choosing an axis.
Only the measured separated tests and their pointwise remainders enter.
The boost and parity of the finite part are proved in V. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {n : ℕ} {P : Separated I V}

abbrev Compose.firstForm (V : Type) [AddCommGroup V] [Module ℂ V] :=
  Z →ₗ[ℂ] Z →ₗ[ℂ] Z →ₗ[ℂ] V

def Compose.leftUnit (i : Fin 2) : Z := if i = 0 then (1,0) else (0,1)

def Compose.firstTensor (A : SL2 →* (V ≃ₗ[ℂ] V)) (X : firstForm V) : Prop :=
  ∀ r x y z, A r (X x y z) =
    X (spinorProduct (r : Mat2) x) (dottedImage r y) (dottedImage r z)

def Compose.meanRemainder (P : Separated I V) (d : Fin n → ℝ → ℂ)
    (X : Fin n → firstForm V) (U : Z → Fin 2 → I → ℝ → ℂ) : Prop :=
  ∀ z i p, Tendsto (fun t => U z i p t -
    ∑ j, d j t • P.eval p (X j (leftUnit i) z z)) atTop (𝓝 0)

variable {d : Fin n → ℝ → ℂ} {X : Fin n → firstForm V}
    {U : Z → Fin 2 → I → ℝ → ℂ} (err : meanRemainder P d X U)
    (law : ∀ j, firstTensor A (X j)) (fp : FinitePart)

def Compose.meanWords (err : meanRemainder P d X U)
    (z : Z) (i : Fin 2) : AngularWord P Unit where
  n := n
  c := d
  field _ j := X j (leftUnit i) z z
  test _ := U z i
  rem _ := err z i

def Compose.meanForm (fp : FinitePart) (d : Fin n → ℝ → ℂ) (X : Fin n → firstForm V) :
    firstForm V := ∑ j, fp.value (d j) • X j

include law in
theorem Compose.mean_tensor : firstTensor A (meanForm fp d X) := by
  intro r x y z
  simp only [meanForm,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,law _ r x y z]

theorem Compose.mean_slot (z : Z) (i : Fin 2) :
    (meanWords err z i).part fp () = meanForm fp d X (leftUnit i) z z := by
  simp only [AngularWord.part,meanWords,meanForm,LinearMap.sum_apply,LinearMap.smul_apply]

theorem Compose.mean_form (z : Z) :
    meanComponent fp (meanWords err z) (rayColumn z) = meanForm fp d X (bar z) z z := by
  have e : bar z = conj z.1 • leftUnit 0 + conj z.2 • leftUnit 1 := by
    ext <;> simp [bar,leftUnit]
  rw [meanComponent,Fin.sum_univ_two,mean_slot,mean_slot,e]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rfl

theorem Compose.undotted_bar (r : SL2) (z : Z) :
    spinorProduct (r : Mat2) (bar z) = bar (dottedImage r z) := by
  simp [dottedImage,spinTranspose,pullSpinor,spinorProduct,Complex.star_def,bar]

include law in
theorem Compose.mean_parity (z : Z) :
    A spinCenter (meanComponent fp (meanWords err z) (rayColumn z)) =
      - meanComponent fp (meanWords err z) (rayColumn z) := by
  rw [mean_form,mean_tensor law fp,undotted_bar,central_dotted]
  have e : bar ((-1:ℂ) • z) = -bar z := by ext <;> simp [bar]
  rw [e]
  simp

include law in
theorem Compose.mean_rapidity (hz : direction z 0 = 1) (t : ℝ) :
    A (labBoost z t) (meanComponent fp (meanWords err z) (rayColumn z)) =
      (Real.exp (t*(3/2)) : ℂ) • meanComponent fp (meanWords err z) (rayColumn z) := by
  have h : bar ((Real.exp (t/2):ℂ) • z) = (Real.exp (t/2):ℂ) • bar z := by
    simp [bar,-Complex.ofReal_exp]
  rw [mean_form,mean_tensor law fp,undotted_bar,lab_boost_axis hz,h]
  simp only [map_smul,LinearMap.smul_apply,smul_smul,← Complex.ofReal_mul,← Real.exp_add]
  rw [show t/2 + (t/2 + t/2) = t*(3/2) by ring]

#print axioms XuGap.Compose.mean_tensor
#print axioms XuGap.Compose.mean_slot
#print axioms XuGap.Compose.mean_form
#print axioms XuGap.Compose.undotted_bar
#print axioms XuGap.Compose.mean_parity
#print axioms XuGap.Compose.mean_rapidity
end XuGap
