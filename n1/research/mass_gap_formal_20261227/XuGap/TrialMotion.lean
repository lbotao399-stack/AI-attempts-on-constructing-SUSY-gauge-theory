import XuGap.MatrixMotion

/-!
# Differentiating each finite transfer radius in operator norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable {Y Z : ℝ → ℝ → H →L[ℂ] H} {t : ℝ}

def CornerSlope (Y : ℝ → ℝ → H →L[ℂ] H) (D : ℝ → H →L[ℂ] H) (t : ℝ) : Prop :=
  ∀ j : ℕ, HasDerivAt (fun a => Y a (1+(j:ℝ))) (D (1+(j:ℝ))) t

variable (S e) (h : CornerSlope Y D t) (g : CornerSlope Z F t)

include h in
theorem CornerSlope.matrix (f : TimeTest) (j k : ℕ) :
    HasDerivAt (fun a => lowMatrix S e (Y a) f j k) (lowMatrix S e D f j k) t :=
  ((transferCell S e f j k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h (j+k))

include h g in
theorem CornerSlope.low (n : ℕ) (K : ℝ) :
    HasDerivAt (fun a => lowPair S e (Y a) (Z a) n K)
      (lowPair S e D (Z t) n K + lowPair S e (Y t) F n K) t := by
  simp only [lowPair,← Finset.sum_add_distrib]
  refine HasDerivAt.sum fun j _ => HasDerivAt.sum fun l _ => ?_
  exact (h.matrix S e _ j l).mul (HasDerivAt.sum fun k _ =>
    (g.matrix S e _ l k).mul_const ((S.rescale e).resolution.band k))

include h g in
theorem CornerSlope.trial (c : ℝ) (k : ℕ) :
    HasDerivAt (fun a => pairTrial S e (Y a) (Z a) c k)
      (pairTrial S e D (Z t) c k + pairTrial S e (Y t) F c k) t := by
  have p := ((h.low S e g (⌊c⌋₊+1) (2^(k+firstShell (⌊c⌋₊+1)))).const_mul
    (S.cut (c*e))).mul_const (S.cut (c*e))
  simp only [mul_add,add_mul] at p
  exact p

#print axioms XuGap.CornerSlope.matrix
#print axioms XuGap.CornerSlope.low
#print axioms XuGap.CornerSlope.trial

end XuGap
