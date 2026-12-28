import XuGap.KernelSection

/-!
# The rank-four pair on arbitrary backgrounds and on the reference field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {X K : Type*} [MeasurableSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The two profiles multiply the same evaluated kernel, with one
charge conjugation. Disjointness is used in identifying the actual
pair insertion, and is unnecessary for the sign. -/
structure PairedProfiles (X K : Type*) [MeasurableSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  μ : Measure X
  E : X → (Fin 4 → ℂ) →ₗ[ℂ] K
  f : X → ℝ
  g : X → ℝ
  left : KernelProfile μ E f
  right : KernelProfile μ E g
  P : KernelPairing (Fin 4)
  frame : ∀ z x y, ⟪E z (P.J x), E z (P.J y)⟫_ℂ = ⟪E z y,E z x⟫_ℂ

variable (A : PairedProfiles X K)

def PairedProfiles.value : ℂ :=
  compressedPair (profileMatrix A.μ A.E A.f) (profileMatrix A.μ A.E A.g)

theorem PairedProfiles.sign : 0 ≤ A.value :=
  A.P.nonnegative A.left.nonnegative A.right.nonnegative (A.left.commutes A.P A.frame)

theorem PairedProfiles.real : (A.value.re:ℂ) = A.value :=
  (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using A.sign)).symm

/-- At other ranks the two-bilinear coefficient is zero. There
is no conditioning of the vacuum on the rank-four event. -/
def finePair (m : Option (PairedProfiles X K)) (p u : ℝ) : ℝ :=
  match m with
  | none => 0
  | some pair => p * u^2 * pair.value.re

theorem finePair_sign (m : Option (PairedProfiles X K)) {p : ℝ} (hp : 0 ≤ p) (u : ℝ) :
    0 ≤ finePair m p u := by
  cases m with
  | none => exact le_rfl
  | some pair =>
    exact mul_nonneg (mul_nonneg hp (sq_nonneg u)) (Complex.nonneg_iff.mp pair.sign).1

variable [TopologicalSpace X]

structure SmoothPair (X K : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] extends PairedProfiles X K where
  open_pos : μ.IsOpenPosMeasure
  sections : VisibleSections E
  regular_f : Continuous f
  regular_g : Continuous g
  positive_f : ∃ z, 0 < f z
  positive_g : ∃ z, 0 < g z

variable (T : SmoothPair X K)

theorem SmoothPair.left_definite : (profileMatrix T.μ T.E T.f).PosDef := by
  letI := T.open_pos
  exact T.left.definite T.sections T.regular_f T.positive_f

theorem SmoothPair.right_definite : (profileMatrix T.μ T.E T.g).PosDef := by
  letI := T.open_pos
  exact T.right.definite T.sections T.regular_g T.positive_g

def SmoothPair.minimum_f := Finset.univ.inf' Finset.univ_nonempty T.left_definite.1.eigenvalues

def SmoothPair.minimum_g := Finset.univ.inf' Finset.univ_nonempty T.right_definite.1.eigenvalues

theorem SmoothPair.minimum_f_pos : 0 < T.minimum_f :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => T.left_definite.eigenvalues_pos i

theorem SmoothPair.minimum_g_pos : 0 < T.minimum_g :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => T.right_definite.eigenvalues_pos i

theorem SmoothPair.lower : 2*T.minimum_f*T.minimum_g ≤ T.value.re := by
  have e : (2:ℂ)*T.minimum_f*T.minimum_g ≤ T.value :=
    T.P.lower T.minimum_f_pos.le T.minimum_g_pos.le
      (kernel_spectral_floor T.left_definite.1 (fun i => Finset.inf'_le _ (Finset.mem_univ i)))
      (kernel_spectral_floor T.right_definite.1 (fun i => Finset.inf'_le _ (Finset.mem_univ i)))
      (T.left.commutes T.P T.frame)
  simpa using (Complex.le_def.mp e).1


#print axioms XuGap.PairedProfiles.sign
#print axioms XuGap.PairedProfiles.real
#print axioms XuGap.finePair_sign
#print axioms XuGap.SmoothPair.left_definite
#print axioms XuGap.SmoothPair.right_definite
#print axioms XuGap.SmoothPair.minimum_f_pos
#print axioms XuGap.SmoothPair.minimum_g_pos
#print axioms XuGap.SmoothPair.lower

end XuGap
