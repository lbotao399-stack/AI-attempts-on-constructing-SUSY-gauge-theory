import FdConeClaim
import ToVTFamily

/-!
# Small probability boxes have genuinely separated time supports almost everywhere
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {n : ℕ} {E : I → T.H} {K : I → I → ℂ} {b : I} {D : Set I}
variable {g : (Fin n → E4) → ℂ} {X : Set (Fin n → E4)} {H : I → (Fin n → E4) → ℂ} {M : ℝ}

theorem shrink_support {x : E4} {f : ℕ → Test} (s : ShrinksTo x f)
    {Y : Set E4} (h : Y ∈ 𝓝 x) : ∀ᶠ j in atTop, tsupport (f j) ⊆ Y := by
  obtain ⟨δ,d,k⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)]
    with j hj y hy
  exact k (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ((s j).2.2 hy)).trans_lt hj))

theorem shrink_before {x y : E4} {f h : ℕ → Test} (a : ShrinksTo x f) (b : ShrinksTo y h)
    (d : x 0 < y 0) : ∀ᶠ j in atTop, BoxBefore (f j) (h j) := by
  obtain ⟨t,l,r⟩ := exists_between d
  have p : Continuous (fun v : E4 => v 0) :=
    (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).continuous
  have u : {v : E4 | v 0 < t} ∈ 𝓝 x := p.continuousAt (Iio_mem_nhds l)
  have v : {v : E4 | t < v 0} ∈ 𝓝 y := p.continuousAt (Ioi_mem_nhds r)
  filter_upwards [shrink_support a u,shrink_support b v] with j hj kj z hz w hw
  exact lt_trans (hj hz) (kj hw)

theorem time_boxes {x : Fin n → E4} {f : Fin n → ℕ → Test}
    (h : ∀ i, ShrinksTo (x i) (f i)) (a : ∀ i, 0 < x i 0)
    (q : Function.Injective (fun i => x i 0)) :
    ∀ᶠ j in atTop, TimeBoxes (fun i => f i j) := by
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    have p : Continuous (fun v : E4 => v 0) :=
      (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).continuous
    exact shrink_support (h i) (Y := {z | 0 < z 0}) (p.continuousAt (Ioi_mem_nhds (a i)))
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases e : i = j
  · exact .of_forall fun _ hj => (hj e).elim
  rcases lt_or_gt_of_ne (show x i 0 ≠ x j 0 from q.ne e) with l | r
  · exact (shrink_before (h i) (h j) l).mono fun _ z _ => Or.inl z
  exact (shrink_before (h j) (h i) r).mono fun _ z _ => Or.inr z

#print axioms FieldReconstruction.shrink_support
#print axioms FieldReconstruction.shrink_before
#print axioms FieldReconstruction.time_boxes
end FieldReconstruction
