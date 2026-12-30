import XuGap.CommonSmear
import XuGap.CommonProducts

/-!
# The actual all-cell numerator on the draft regulator

Keep the prescribed scalar for each field explicit. The product is
the list product in the given order, before taking the Berezin
reading. The vacuum never occurs inside this integral.
-/

noncomputable section
open LatticeGap GoT MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.CommonOS
namespace XuGap.Filled

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (c : Fin k → ℂ)

def shifted (j : Fin k) (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  R.smear i N (V j) (f j) U - algebraMap ℂ _ (c j)

def integrand (U : Config (tr.size i N)) : ℂ :=
  (gaugeDensity (tr.β i N) U : ℂ) *
    berezin U (tr.m i N) (productRead (shifted R i N V f c) U)

def numerator : ℂ := ∫ U, integrand R i N V f c U ∂linkMeasure (tr.size i N)

theorem shifted_expansion (j : Fin k) : Expansion (shifted R i N V f c j) :=
  (smear_expansion _ _ _ _ _).minus (Expansion.const _)

theorem full_continuity : Continuous (integrand R i N V f c) :=
  weighted_read _ _ <| product_expansion _ <| shifted_expansion R i N V f c

theorem full_integral :
    Integrable (integrand R i N V f c) (linkMeasure (tr.size i N)) :=
  read_integrable _ _ <| product_expansion _ <| shifted_expansion R i N V f c

def mean : Fin k → ℂ :=
  fun j => expect (tr.β i N) (tr.m i N) (R.smear i N (V j) (f j))

theorem normalized :
    R.corr i N V f =
      numerator R i N V f (mean R i N V f) /
        (denominator (n := tr.size i N) (tr.β i N) (tr.m i N) : ℂ) := rfl

#print axioms XuGap.Filled.shifted
#print axioms XuGap.Filled.integrand
#print axioms XuGap.Filled.numerator
#print axioms XuGap.Filled.shifted_expansion
#print axioms XuGap.Filled.full_continuity
#print axioms XuGap.Filled.full_integral
#print axioms XuGap.Filled.mean
#print axioms XuGap.Filled.normalized

end XuGap.Filled
