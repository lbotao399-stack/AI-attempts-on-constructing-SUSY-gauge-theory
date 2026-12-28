import XuGap.UnitSeparation

noncomputable section
open Filter MeasureTheory
open scoped Classical
namespace XuGap
variable {Z E : Type*} [AddCommGroup Z] [Module ℂ Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A fixed actual radial coefficient roster before choosing a spinor.
The physical field columns and remainder both depend linearly on the
same dotted polarization. The integral/growth inputs are the original
weighted spatial word estimates. -/
structure CommonLinearWilsonFamily (Z E : Type*) [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  n : ℕ
  c : Fin n → ℝ → ℂ
  O : Fin n → Z →ₗ[ℂ] E
  R : ℝ → Z →ₗ[ℂ] E
  local_c : ∀ i t, 0 ≤ t → IntervalIntegrable (c i) volume 0 t
  local_R : ∀ z t, 0 ≤ t → IntervalIntegrable (fun w => R w z) volume 0 t
  measurable : ∀ z, AEStronglyMeasurable (fun w => R w z) (volume.restrict (Set.Ioi 0))
  decay : ∀ z, ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ‖R t z‖ ≤ C * Real.exp (-δ*t)

def CommonLinearWilsonFamily.word (A : CommonLinearWilsonFamily Z E) (z : Z) :
    WilsonWord E where
  n := A.n
  c := A.c
  O i := A.O i z
  R t := A.R t z
  local_c := A.local_c
  local_R := A.local_R z
  measurable := A.measurable z
  decay := A.decay z

def CommonLinearWilsonFamily.lin (A : CommonLinearWilsonFamily Z E) (t : ℝ) :
    Z →ₗ[ℂ] E :=
  (∑ i, A.c i t • A.O i) + A.R t

theorem CommonLinearWilsonFamily.word_field (A : CommonLinearWilsonFamily Z E)
    (z : Z) (t : ℝ) : (A.word z).field t = A.lin t z := by
  simp [WilsonWord.field,CommonLinearWilsonFamily.word,
    CommonLinearWilsonFamily.lin,LinearMap.sum_apply]

variable {Ω A B I V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : Separated I V}
  {D : AngularExpansion Ω A B} {S : DottedSpin V Z}

/-- The direct physical construction does not read K.i. The genuine
local field part is evaluated by C.full, and only the fixed actual
radial word is given a weighted operator representation. -/
def UnitGradient.fromCommonLinearFamily (w : Ω) (v : V)
    (N : AngularWord P (B × Z)) (L : B → I → ℝ → Z →ₗ[ℂ] ℂ)
    (hL : ∀ b i z, N.test (b,z) i =ᶠ[atTop] fun t => L b i t z)
    (A : CommonLinearWilsonFamily Z E) : UnitGradient D S P E where
  w := w
  v := v
  i := 0
  N := N
  L := L
  hL := hL
  ray := A.word
  lin := A.lin
  hlin z t _ := A.word_field z t

#print axioms XuGap.CommonLinearWilsonFamily.word_field
#print axioms XuGap.UnitGradient.fromCommonLinearFamily
end XuGap
