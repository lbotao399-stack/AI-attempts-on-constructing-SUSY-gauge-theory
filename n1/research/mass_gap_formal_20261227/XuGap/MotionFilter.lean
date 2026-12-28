import XuGap.MotionLimit

/-!
# One bounded linear measurement of both parts of a displacement

The smears and ordered products stay on the original common domain.
Only their two bounded readings are postcomposed.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {O V H : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {v : ℂ} {p q : H →L[ℂ] H} {b : ℝ}

variable (F : H →L[ℂ] H) (hp : ∀ x, F (p x) = p (F x)) (hq : ∀ x, F (q x) = q (F x))

theorem TestOrbit.Paired.map {T : O} {a c : ℝ → O} {X : TestOrbit T a V}
    {Y : TestOrbit T c V} {r : O →ₗ[ℂ] H} (d : X.Paired Y r) :
    X.Paired Y (F.toLinearMap.comp r) := by
  obtain ⟨K,hK⟩ := d
  refine ⟨((ContinuousLinearMap.compL ℝ V H H) (F.restrictScalars ℝ)).comp K,?_⟩
  intro x y
  change F (K x y) = F (r _)
  rw [hK]

def SmearedPair.measure (A : SmearedPair O V v p q)
    (hp : ∀ x, F (p x) = p (F x)) (hq : ∀ x, F (q x) = q (F x)) :
    SmearedPair O V v p q where
  Q := A.Q
  P := A.P
  T := A.T
  x := A.x
  y := A.y
  read := F.toLinearMap.comp A.read
  lift := F.toLinearMap.comp A.lift
  tests := ⟨A.tests.ax,A.tests.ay,A.tests.sx,A.tests.sy,
    A.tests.left.map F,A.tests.right.map F⟩
  translate u B h := by
    change F (A.read _) = p (F (A.lift B))
    rw [A.translate u B h,hp]
  charge u B h := by
    change F (A.read _) = q (F (A.lift B))
    rw [A.charge u B h,hq]

theorem SmearedPair.measure_N (A : SmearedPair O V v p q) (t : ℝ) :
    (A.measure F hp hq).N t = F (A.N t) := by
  rw [N,N,map_smul]
  rfl

theorem SmearedPair.measure_M (A : SmearedPair O V v p q) (t : ℝ) :
    (A.measure F hp hq).M t = F (A.M t) := by
  rw [M,M,map_smul]
  rfl

def RayLimit.map {a : ℕ → ℝ → H} {c : ℝ → H} (d : RayLimit b a c) :
    RayLimit b (fun j t => F (a j t)) (fun t => F (c t)) where
  bound t := ‖F‖ * d.bound t
  cost := d.cost.const_mul _
  measurable j := F.continuous.comp_aestronglyMeasurable (d.measurable j)
  uniform j t h := (F.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (d.uniform j t h) (norm_nonneg _))
  point t h := (F.continuous.tendsto _).comp (d.point t h)

def MotionLimit.measure (D : MotionLimit O V v p q b)
    (hp : ∀ x, F (p x) = p (F x)) (hq : ∀ x, F (q x) = q (F x)) :
    MotionLimit O V v p q b where
  A j := (D.A j).measure F hp hq
  U := F D.U
  plus := F D.plus
  minus := F D.minus
  W := F D.W
  N t := F (D.N t)
  M t := F (D.M t)
  unit := (F.continuous.tendsto _).comp D.unit
  right := (F.continuous.tendsto _).comp D.right
  left := (F.continuous.tendsto _).comp D.left
  far := (F.continuous.tendsto _).comp D.far
  gradient := by
    rw [show (fun j => ((D.A j).measure F hp hq).N) = (fun j t => F ((D.A j).N t))
      from funext fun j => funext fun t => (D.A j).measure_N F hp hq t]
    exact D.gradient.map F
  exactPart := by
    rw [show (fun j => ((D.A j).measure F hp hq).M) = (fun j t => F ((D.A j).M t))
      from funext fun j => funext fun t => (D.A j).measure_M F hp hq t]
    exact D.exactPart.map F

#print axioms XuGap.TestOrbit.Paired.map
#print axioms XuGap.SmearedPair.measure_N
#print axioms XuGap.SmearedPair.measure_M

end XuGap
