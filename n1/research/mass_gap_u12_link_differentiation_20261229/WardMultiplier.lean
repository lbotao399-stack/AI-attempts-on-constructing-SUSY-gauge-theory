import XuGap.WardLinks

/-!
# Odd primitive on a literal multiplier with arbitrary followers

The equation changes the whole word. Splitting off a prefix leaves its
own equation and one signed deletion of the suffix. All represented
coefficients stay in the original gauge integral.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory Finset XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {J : Type} [Fintype J]

theorem erase_product (z : Test J) (l : List (Test J)) (x : Bra J) :
    leftErase z (letters l * x) =
      leftErase z (letters l) * x + (-1:ℂ)^l.length • (letters l * leftErase z x) := by
  induction l with
  | nil =>
    change leftErase z (1*x) = leftErase z 1*x+(-1:ℂ)^0 • (1*leftErase z x)
    rw [one_mul,leftErase_empty,zero_mul,pow_zero,one_smul,one_mul,zero_add]
  | cons u l ih =>
    rw [letters_cons,mul_assoc,leftErase_step,leftErase_step,ih,mul_add,
      sub_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_assoc,mul_assoc,
      List.length_cons,pow_succ',neg_one_mul,neg_smul]
    abel

variable {n : ℕ} [NeZero n]

theorem dirac_product (U : Config n) (g : Test (Slot n)) (l : List (Test (Slot n)))
    (x : Bra (Slot n)) :
    dirac U g (letters l) * x =
      dirac U g (letters l * x) +
        (-1:ℂ)^l.length • (letters l * leftErase (g ᵥ* ((1-overlap U)*(-charge))) x) := by
  rw [dirac_apply,dirac_apply,erase_product,sub_mul,mul_assoc]
  abel

variable {r : XuGap.ActualU1FiniteRegulator} {x y : Word r}

theorem Span.mul_word (hx : Span (actualDomain r) x) (hy : Span (actualDomain r) y) :
    Span (actualDomain r) (fun U => x U * y U) := by
  induction hx with
  | unit =>
    change Span (actualDomain r) (fun U => 1 * y U)
    simpa only [one_mul] using hy
  | zero => simp only [zero_mul]; exact .zero
  | @prepend f x hf _ ih =>
    change Span (actualDomain r) (fun U => (gen (f U) * x U) * y U)
    simp only [mul_assoc]
    exact Span.prepend (D := actualDomain r) (u := f) hf ih
  | add _ _ ih jh => simp only [add_mul]; exact .add ih jh
  | sub _ _ ih jh => simp only [sub_mul]; exact .sub ih jh
  | smul hc _ ih => simp only [Algebra.smul_mul_assoc]; exact .smul hc ih

theorem Span.delete_dx {g : SourceRow r}
    (hg : Covered r g) (hx : Span (actualDomain r) x) :
    Span (actualDomain r) (fun U => leftErase (dxKernel r g U) (x U)) := by
  have h := Span.erase (D := actualDomain r) (v := fun U => g U - dxRow r g U)
    ((actualDomain r).row_sub hg (covered_dx r hg)) hx
  change Span (actualDomain r)
    (fun U => leftErase ((g U - g U ᵥ* overlap U) ᵥ* charge) (x U)) at h
  simp only [delete_row,erase_neg] at h
  simpa only [neg_neg] using h.neg

def withPrefix (p : List (SourceRow r)) (x : Word r) : Word r :=
  fun U => letters (atLinks p U) * x U

def literal (p : List (SourceRow r)) (x : Word r) (g : SourceRow r) : Word r :=
  fun U => dirac U (g U) (letters (atLinks p U)) * x U

def follower (p : List (SourceRow r)) (x : Word r) (g : SourceRow r) : Word r :=
  withPrefix p (fun U => leftErase (dxKernel r g U) (x U))

theorem literal_split (p : List (SourceRow r)) (x : Word r) (g : SourceRow r)
    (U : r.gaugeConfig) :
    literal p x g U = dirac U (g U) (withPrefix p x U) +
      (-1:ℂ)^p.length • follower p x g U := by
  rw [literal,dirac_product,links_length]
  rfl

#print axioms XuGap.Measured.erase_product
#print axioms XuGap.Measured.dirac_product
#print axioms XuGap.Measured.Span.mul_word
#print axioms XuGap.Measured.Span.delete_dx
#print axioms XuGap.Measured.withPrefix
#print axioms XuGap.Measured.literal
#print axioms XuGap.Measured.follower
#print axioms XuGap.Measured.literal_split

end XuGap.Measured
