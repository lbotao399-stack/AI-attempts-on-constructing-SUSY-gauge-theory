import XuGap.PhysicalPoint
import XuGap.DirectionalMatch

/-!
# Shared local tensors on a spacelike ray

At each positive physical cut the weighted Wilson remainder tends
to zero. The sum preceding the remainder uses precisely the scalar
functions and point fields of the two Euclidean angular expansions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}
variable {I A : Type} {P : Separated I V}
  (U : Fin 2 → AngularWord P Unit) (G : AngularWord P A) (y₀ : A)

def localRay (u : WeylPair) (t : ℝ) : V :=
  (∑ i, u i • (U i).localSum () t) + G.localSum y₀ t

def MultipletChart.sharedRay (C : MultipletChart Z F) (x : Spatial) (s : V)
    (u : WeylPair) : Prop :=
  ∀ c, 0 < c → Tendsto
    (fun t => C.lineW x s (F.rayCurrent u) (Real.exp (-t)) c -
      C.full (localRay U G y₀ u t) c) atTop (𝓝 0)

theorem MultipletChart.shared_bound {m : ℕ} {R : ℝ → H →L[ℂ] H} (h : Tendsto R atTop (𝓝 0))
    (a : ∀ c, 0 < c → ∀ᶠ t in atTop,
      C.lineW x s (F.rayCurrent u) (Real.exp (-t)) c =
        C.full (localRay U G y₀ u t) c + J.restore m (R t) c) :
    C.sharedRay U G y₀ x s u := by
  intro c hc
  have k := ((J.restoreAt m c).continuous.tendsto 0).comp h
  rw [map_zero] at k
  refine k.congr' ?_
  filter_upwards [a c hc] with t ht
  rw [ht,add_sub_cancel_left]
  rfl

def MultipletChart.onCut (C : MultipletChart Z F) (c : ℝ) : V →ₗ[ℂ] H →L[ℂ] H :=
  (LinearMap.proj c).comp C.full

theorem AngularWord.ray_value (D : FinitePart) (u : WeylPair) (C : MultipletChart Z F) (c : ℝ) :
    D.HasValue (fun t => C.full (localRay U G y₀ u t) c)
      (C.full (meanComponent D U u + G.part D y₀) c) := by
  let k := C.onCut c
  have h := D.sum Finset.univ (fun i t => u i • k ((U i).localSum () t))
    (fun i => u i • k ((U i).part D ())) (fun i => ((U i).local_value D k ()).smul (u i))
  change D.HasValue (fun t => k (localRay U G y₀ u t)) (k (meanComponent D U u + G.part D y₀))
  simp only [localRay,meanComponent,map_add,map_sum,map_smul]
  exact h.add (G.local_value D k y₀)

variable {U G y₀}

theorem MultipletChart.sharedRay.part (h : C.sharedRay U G y₀ x s u)
    (D : FinitePart) (hc : 0 < c) :
    D.HasValue (fun t => C.lineW x s (F.rayCurrent u) (Real.exp (-t)) c)
      (C.full (meanComponent D U u + G.part D y₀) c) := by
  have k := (AngularWord.ray_value U G y₀ D u C c).add (D.of_limit (h c hc))
  rw [add_zero] at k
  apply k.congr
  filter_upwards with t
  abel

#print axioms XuGap.MultipletChart.shared_bound
#print axioms XuGap.AngularWord.ray_value
#print axioms XuGap.MultipletChart.sharedRay.part

end XuGap
