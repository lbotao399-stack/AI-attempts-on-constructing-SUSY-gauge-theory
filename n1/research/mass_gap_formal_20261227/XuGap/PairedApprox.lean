import XuGap.PlacedLocal
import XuGap.ApproxControl

/-!
# A common sequence for growth, localization and the cutoff limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {D : ℝ → H →L[ℂ] H} {r R C : ℝ} {p : Bool} {m : ℕ}
variable {F : ℝ → H →L[ℂ] H} {q : Bool} {x y : Spatial} {b : ContDiffBump (0:ℝ)}
  (d : FieldApprox X e r p D) (f : FieldApprox X e r q F)
  (hd : ∀ᶠ n in atTop, SliceGrowth ((d.A n).corner e) m C)
  (hf : ∀ᶠ n in atTop, SliceGrowth ((f.A n).corner e) m C)
  (hs : 6*(r+b.rOut) < ‖y-x‖)
  (hx : r+‖x‖ ≤ R) (hy : r+‖y‖ ≤ R)

theorem FieldApprox.placed_limit (y : Spatial) (j : ℕ) :
    Tendsto (fun n => ((d.A n).placed e y).corner e (1+(j:ℝ))) atTop
      (𝓝 (S.atSite e y D (1+(j:ℝ)))) := by
  simp_rw [CoreField.placed_corner]
  exact ((S.transport ((e:ℝ)⁻¹ • spaceVector y)).continuous.tendsto _).comp (d.limit j)

theorem FieldApprox.placed_inside (n : ℕ) (y : Spatial) (h : r+‖y‖ ≤ R) :
    LocalCorePair X.fields (columnBall e R 0) p ((d.A n).placed e y) := by
  have hi := columnBall_enlarge e y h
  have ha := X.placed_local e _ y (d.radius n)
  exact ⟨ha.1.enlarge hi,ha.2.enlarge hi⟩

include hd hf hs hx hy in
theorem FieldApprox.pairs :
    ∃ W : ℕ → PolynomialPair S e m C b,
      MatrixLimit (fun n => (W n).left.corner e) (S.atSite e x D) atTop ∧
      MatrixLimit (fun n => (W n).right.corner e) (S.atSite e y F) atTop ∧
      ∀ n, LocalCorePair X.fields (columnBall e R 0) (p ^^ q) ((W n).left.product (W n).right) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.and hf)
  have ha (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  refine ⟨fun n => X.spaced e (d.radius (n+N)) (f.radius (n+N)) hs
    (ha n).1 (ha n).2,fun j => ?_,fun j => ?_,fun n => ?_⟩
  · exact (tendsto_add_atTop_iff_nat N).mpr (d.placed_limit x j)
  · exact (tendsto_add_atTop_iff_nat N).mpr (f.placed_limit y j)
  · exact (d.placed_inside (n+N) x hx).product (f.placed_inside (n+N) y hy)

def JointSpectrum.atPair (S : JointSpectrum H) (e : GapScale) (x y : Spatial)
    (D F : ℝ → H →L[ℂ] H) :=
  pairSlice S e (S.atSite e x D) (S.atSite e y F)

include hd hf hs hx hy in
theorem FieldApprox.paired {k : ℕ} {K : ℝ} (a : PairCost S m C b k K) :
    ∃ w : FieldApprox X e R (p ^^ q) (S.atPair e x y D F), w.k = k ∧ w.K = K ∧
      ∀ t : ℝ, Tendsto (fun n => (w.A n).corner e t) atTop (𝓝 (S.atPair e x y D F t)) := by
  obtain ⟨W,h,g,hw⟩ := d.pairs f hd hf hs hx hy
  exact ⟨{
    A := fun n => (W n).left.product (W n).right
    radius := hw
    k := k
    K := K
    growth := fun n => a.growth e (W n)
    limit := fun _ => a.corner_limit W h g _
  },rfl,rfl,a.corner_limit W h g⟩

#print axioms XuGap.FieldApprox.placed_limit
#print axioms XuGap.FieldApprox.placed_inside
#print axioms XuGap.FieldApprox.pairs
#print axioms XuGap.FieldApprox.paired

end XuGap
