import LatticeGap.Fields
import XuGap.ActualFilledCenteredNative948

/-! Contact-aware evaluation on the exact draft Raw carrier. Genuine ordinary
microscopic rows and the fixed U01 charge give the original left contact.
Removing p pairs in left-source coordinates contributes (-1)^p, canceled by
leftSourceCoefficient's slot-order conversion. The ordinary evaluation below
therefore adds the contact for the first pair, with its matching sign.
The code defines a finite linear evaluation, not an algebra homomorphism or a
choice of the full word integral. Actual all-degree source equality is the
separate original finite matching identity, and the selected field dictionary
and actual RG estimates remain separate. -/
noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledCentered

variable {n : ℕ} [NeZero n]
abbrev NativeRow (n : ℕ) := Slot n → ℂ

/-- The exact strict native U01 evaluator, reused on the identical ordinary slots. -/
abbrev fineContact (f g : NativeRow n) : ℂ :=
  XuGap.ActualFilledCenteredNative948.fineContact f g

abbrev ordinaryCentered (fs : List (NativeRow n)) : Obs n :=
  XuGap.ActualFilledCenteredNative948.centered fs

theorem ordinaryCentered_pair (f g : NativeRow n) :
    ordinaryCentered [f,g] =
      row f * row g + algebraMap ℂ (Obs n) (fineContact f g) :=
  XuGap.ActualFilledCenteredNative948.centered_pair f g

theorem ordinaryCentered_empty :
    ordinaryCentered ([] : List (NativeRow n)) = 1 :=
  XuGap.ActualFilledCenteredNative948.centered_empty

theorem ordinaryCentered_single (f : NativeRow n) : ordinaryCentered [f] = row f :=
  XuGap.ActualFilledCenteredNative948.centered_single f

/-- Bare bosonic coefficient of the literal factor, scalar 1 for a spin slot. -/
def gaugeFactor (U : Config n) (x : Site n) : Factor → ℂ
  | (.curv ds ρ σ, a) =>
      (ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ))) x a
  | (.gluino _ _, _) => 1

/-- Ordinary row for a spin factor, none for a clover factor. Not a projected
or fitted substitute: its path is the exact draft spinDiffs. -/
def spinFactor (U : Config n) (x : Site n) : Factor → Option (NativeRow n)
  | (.curv _ _ _, _) => none
  | (.gluino ds α, a) => some (spinDiffs U ds (x, α, a))

/-- Evaluate one raw word. The physical factor belongs to the COMPLETE original
word weight, including removed paired slots. -/
def centeredWordAt (a : ℝ) (U : Config n) (x : Site n) (l : List Factor) : Obs n :=
  (((a ^ (-(wordWeight l : ℝ) / 2) : ℝ) : ℂ) *
    (l.map (gaugeFactor U x)).prod) •
        ordinaryCentered (l.filterMap (spinFactor U x))

/-- The same draft Raw carrier; centered evaluation is linear, not an algebra
homomorphism. Thus a contact may create a genuine gauge scalar without putting
an empty word into the original dimension-constrained Raw polynomial. -/
def centeredPolyAt (a : ℝ) (U : Config n) (x : Site n) : Raw →ₗ[ℂ] Obs n :=
  Finsupp.linearCombination ℂ
    (fun l : FreeMonoid Factor => centeredWordAt a U x l.toList) ∘ₗ
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Factor)).toLinearMap

theorem centeredPolyAt_monomial (a : ℝ) (U : Config n) (x : Site n)
    (l : List Factor) : centeredPolyAt a U x (word l) = centeredWordAt a U x l := by
  change Finsupp.linearCombination ℂ
    (fun l : FreeMonoid Factor => centeredWordAt a U x l.toList)
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (word l)) = _
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Factor)
      (word l) = Finsupp.single (FreeMonoid.ofList l) 1 := by
    induction l with
    | nil => simp [word, MonoidAlgebra.one_def]
    | cons p ps ih =>
      change FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (FreeAlgebra.ι ℂ p * word ps) = _
      rw [map_mul, ih]
      have hp : FreeAlgebra.equivMonoidAlgebraFreeMonoid
          (FreeAlgebra.ι ℂ p) = Finsupp.single (FreeMonoid.of p) 1 := by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      rw [hp, MonoidAlgebra.single_mul_single, one_mul]
      rfl
  rw [h]
  simp

/-- The actual numerical dictionary factor converting one generated bare
stencil coefficient into the draft physical Raw convention. The caller's
coefficient c is the selected numerical lift/column coefficient, not an
independent physical field. -/
def rawCoefficient (a ρ : ℝ) (l : List Factor) (q : ℕ) (c : ℂ) : ℂ :=
  ((a ^ ((wordWeight l : ℝ)/2 - 4) : ℝ) : ℂ) * ((ρ^q : ℝ) : ℂ) * c

/-- Exposed unscaled actual centered stencil word, with its full gauge factor
and the original ordered microscopic spin rows. -/
def unscaledCenteredWord (U : Config n) (x : Site n) (l : List Factor) : Obs n :=
  (l.map (gaugeFactor U x)).prod • ordinaryCentered (l.filterMap (spinFactor U x))

theorem physicalScale_cancel (a : ℝ) (ha : 0 < a) (w : ℝ) :
    a^ (4 : ℕ) * a^(w-4) * a^(-w) = 1 := by
  rw [← Real.rpow_natCast a 4, ← Real.rpow_add ha, ← Real.rpow_add ha]
  have hh : ((4 : ℕ) : ℝ) + (w-4) + -w = 0 := by norm_num <;> ring
  rw [hh, Real.rpow_zero]

/-- Exact physical-scale cancellation of one actual generated dictionary
monomial. The contact-aware evaluator retains the original full word weight
through every internal matching. -/
theorem generated_monomial_read (a ρ : ℝ) (ha : 0 < a) (U : Config n)
    (x : Site n) (l : List Factor) (q : ℕ) (c f : ℂ) :
    (((a^4 : ℝ) : ℂ) * f * rawCoefficient a ρ l q c) •
      centeredPolyAt a U x (word l) =
    (f * ((ρ^q : ℝ) : ℂ) * c) • unscaledCenteredWord U x l := by
  rw [centeredPolyAt_monomial]
  unfold rawCoefficient centeredWordAt unscaledCenteredWord
  simp only [smul_smul]
  congr 1
  have h := congrArg (fun r : ℝ => (r : ℂ))
    (physicalScale_cancel a ha ((wordWeight l : ℝ)/2))
  push_cast at h
  have hn : -(wordWeight l : ℝ)/2 = -((wordWeight l : ℝ)/2) := by ring
  rw [hn]
  push_cast
  calc
    (a:ℂ)^4 * f * (((a^((wordWeight l : ℝ)/2-4) : ℝ) : ℂ) * (ρ:ℂ)^q * c) *
      (((a^(-((wordWeight l : ℝ)/2)) : ℝ) : ℂ) * (List.map (gaugeFactor U x) l).prod) =
      ((a:ℂ)^4 * ((a^((wordWeight l : ℝ)/2-4) : ℝ) : ℂ) *
       ((a^(-((wordWeight l : ℝ)/2)) : ℝ) : ℂ)) *
        (f * (ρ:ℂ)^q * c * (List.map (gaugeFactor U x) l).prod) := by ring
    _ = _ := by rw [h, one_mul]

#print axioms fineContact
#print axioms ordinaryCentered_pair
#print axioms ordinaryCentered_empty
#print axioms ordinaryCentered_single
#print axioms centeredPolyAt_monomial
#print axioms physicalScale_cancel
#print axioms generated_monomial_read
end LatticeGap.FilledCentered
end
