import XuGap.ForwardGrowth
import XuGap.TiltedPair

/-!
# A common limit for the transported product

All three polynomial costs are chosen after the boost is fixed.
The identity obtained from uniqueness of limits has no such cost.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
    {U V : CoreField S.resolution.smooth} {x y : Spatial} {g : L}
    {φ : ContDiffBump (0:ℝ)} {m : ℕ} {C : ℝ}
variable {A B : ℕ → CoreField S.resolution.smooth} {Y W : ℝ → H →L[ℂ] H}
    {z w : ℂ}

theorem ContinuumSector.tilted_limit (X : ContinuumSector S L ι) (g : L)
    (hr : 0 < r) (hs : 6*(r+r) < ‖y-x‖)
    (ha : ∀ n, LocalCorePair X.fields (columnBall e r x) p (A n))
    (hb : ∀ n, LocalCorePair X.fields (columnBall e r y) q (B n))
    (ga : ∀ n, SliceGrowth ((A n).corner e) m C)
    (gb : ∀ n, SliceGrowth ((B n).corner e) m C)
    (la : MatrixLimit (fun n => ((X.action.symmetry g).map (A n)).corner e) Y atTop)
    (lb : MatrixLimit (fun n => ((X.action.symmetry g).map (B n)).corner e) W atTop)
    (c : ℝ) :
    Tendsto (fun n => ((X.action.symmetry g).map ((A n).product (B n))).corner e c)
      atTop (𝓝 (pairSlice S e Y W c)) := by
  obtain ⟨φ,ht⟩ := X.action.short g e hr
  obtain ⟨K,hk,h⟩ := X.action.bounded g⁻¹
  obtain ⟨j,hj⟩ := exists_nat_ge K
  let M := C*(1+(j:ℝ))^m
  let U (n : ℕ) : PolynomialPair S e m M φ :=
    X.tiltedPair g (ha n) (hb n) hs ht (X.action.forward_growth hk h hj (ga n))
      (X.action.forward_growth hk h hj (gb n))
  obtain ⟨_,_,a⟩ := pairCost_exists S m φ (U 0).first.nonneg
  exact (a.corner_limit (D := Y) (F := W) (l := atTop) U la lb c).congr'
    (Eventually.of_forall fun n =>
      congrArg (fun D : CoreField S.resolution.smooth => D.corner e c)
        (X.action.act_product g (A n) (B n)).symm)

#print axioms XuGap.ContinuumSector.tilted_limit

end XuGap
