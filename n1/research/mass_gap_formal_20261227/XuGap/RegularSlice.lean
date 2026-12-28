import XuGap.CornerCoherence

/-!
# A fixed polynomial order for a family of physical scales

The quantitative constants can be chosen once for all scales and
all pairs of positions with the same spacelike margin.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


structure RegularSlice (e : GapScale) (r : ℝ) (p : Bool) (D : ℝ → H →L[ℂ] H)
    (m : ℕ) (C : ℝ) where
  approx : FieldApprox X e r p D
  compatible : CoherentSlice S e D
  control : ∀ᶠ n in atTop, SliceGrowth ((approx.A n).corner e) m C

variable {X} {e : GapScale} {D : ℝ → H →L[ℂ] H} {r R C : ℝ} {p : Bool} {m : ℕ}
variable {k : ℕ} {K : ℝ} {F : ℝ → H →L[ℂ] H} {q : Bool} {x y : Spatial}
    {b : ContDiffBump (0:ℝ)} (d : RegularSlice X e r p D m C)

include d in
theorem RegularSlice.growth : SliceGrowth D m C := by
  obtain ⟨_,h⟩ := d.control.exists
  refine ⟨h.nonneg,fun j => le_of_tendsto (d.approx.limit j).norm ?_⟩
  filter_upwards [d.control] with n hn
  exact hn.poly j

def RegularSlice.promote (hm : m ≤ k) (hc : C ≤ K) : RegularSlice X e r p D k K :=
  ⟨d.approx,d.compatible,d.control.mono (fun _ h => h.enlarge hm hc)⟩

def FieldApprox.regular (a : FieldApprox X e r p D) (h : CoherentSlice S e D)
    (g : SliceGrowth D m C) : RegularSlice X e r p D (max m (a.k+1)) (C+1) :=
  ⟨a,h,a.control g (le_max_left _ _) (le_max_right _ _) le_rfl⟩

def ContinuumSector.pointRegular (X : ContinuumSector S L ι) (e : GapScale)
    (i : ι) (hr : 0 < r) (g : SliceGrowth (X.pointSlice i e) m C) :
    RegularSlice X e r (X.fields.parity i) (X.pointSlice i e)
      (max m (fieldDegree (X.fields.form i)+1)) (C+1) :=
  (X.pointApprox i e hr).regular (X.point_entry e i).coherent g

def RegularSlice.product (a : PairCost S m C b k K) (f : RegularSlice X e r q F m C)
    (hs : 6*(r+b.rOut) < ‖y-x‖) (hx : r+‖x‖ ≤ R) (hy : r+‖y‖ ≤ R) :
    RegularSlice X e R (p ^^ q) (S.atPair e x y D F) k K :=
  let h := d.approx.paired f.approx d.control f.control hs hx hy a
  {
    approx := h.choose
    compatible := coherent_of_limit h.choose.A h.choose_spec.2.2
    control := Eventually.of_forall fun n =>
      (h.choose.growth n).enlarge h.choose_spec.1.le h.choose_spec.2.1.le
  }

include d in
theorem RegularSlice.product_bound (a : PairCost S m C b k K)
    (f : RegularSlice X e r q F m C)
    (hs : 6*(r+b.rOut) < ‖y-x‖) (hx : r+‖x‖ ≤ R) (hy : r+‖y‖ ≤ R) :
    SliceGrowth (S.atPair e x y D F) k K :=
  (d.product a f hs hx hy).growth

#print axioms XuGap.RegularSlice.growth
#print axioms XuGap.RegularSlice.product_bound

end XuGap
