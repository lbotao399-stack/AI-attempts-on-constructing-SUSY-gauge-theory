import LocalBounds.ReadWilson
/-!
# One explicit collision primitive before all cutoffs

The gradient is chosen as a linear map on the whole dotted space.
The even primitive is the point term plus the angular and radial
finite parts, with no cutoff-dependent invocation of choice. The
higher term belongs to the original dotted-spin subspace.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
open Compose
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {Ω A B I V Z E T W J : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V Z}
    {R : RotationFields V} {A' : RotationTests T} {φ : T →ₗ[ℂ] V →ₗ[ℂ] W} {z : Z}
    {K : UnitGradient D S P E} {F : FinitePart} {g : DottedFrame S z R.q}
    {u : Fin 2 → ℂ} {L : PointBoost R.q} {shell : RotationShell R A' φ J}
    (C : CollisionDescent K F g u L shell)
    (G : AngularMotion D K.N z (R.along u) R.q)

variable {H O : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup O] [NormedSpace ℂ O]

def Compose.collisionEven (M : WilsonWord E) : E :=
  K.i C.primitive + K.i (G.primitive F K.w) + M.integrated F

def Compose.collisionHigh (K : UnitGradient D S P E) (g : DottedFrame S z R.q) : E :=
  K.i (g.higher K.v)

def Compose.collisionLinear (K : UnitGradient D S P E) (F : FinitePart)
    (read : E →L[ℂ] H) : Z →ₗ[ℂ] H :=
  read.toLinearMap.comp (K.gradient F)

theorem Compose.collision_evaluated (U : WilsonWord O) (M : WilsonWord E)
    (j : V →ₗ[ℂ] O) (out : O →L[ℂ] H) (read : E →L[ℂ] H) (p q : H →L[ℂ] H)
    (f n m : ℝ → H) {X : H}
    (match_ray : ∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      j ((∑ i, u i • (C.U i).localSum () t) + G.U.localSum (D.ev K.w) t))
    (hp : ∀ x ∈ ({S.fundamental K.v z, K.angular F z, g.higher K.v} : Set V),
      out (j (R.along u x)) = p (read (K.i x)))
    (hq : ∀ x ∈ ({C.primitive, G.primitive F K.w} : Set V),
      out (j (R.q x)) = q (read (K.i x)))
    (hf : ∀ᶠ t in atTop, out (U.field t) = f t)
    (hn : ∀ t, 0 ≤ t → read ((K.ray z).field t) = n t)
    (hm : ∀ t, 0 ≤ t → read (M.field t) = m t)
    (integral : ∀ b, 0 ≤ b → X = f b +
      (p (∫ t in (0:ℝ)..b, n t) + q (∫ t in (0:ℝ)..b, m t))) :
    X = p (collisionLinear K F read z) + q (read (collisionEven C G M)) +
      p (read (collisionHigh K g)) ∧ S.High (g.higher K.v) := by
  refine ⟨?_,g.high K.v⟩
  have hG : G.U.part F (D.ev K.w) =
      R.along u (K.angular F z) + R.q (G.primitive F K.w) :=
    G.displacement F K.w K.L K.hL
  change X = p (read (K.gradient F z)) +
    q (read (K.i C.primitive + K.i (G.primitive F K.w) + M.integrated F)) +
    p (read (K.i (g.higher K.v)))
  rw [evaluated_initial F U (K.ray z) M out read p q f n m hf hn hm integral,
      U.directional F j C.U u G.U _ match_ray,C.identity,hG,K.apply]
  simp only [map_add,hp _ (Set.mem_insert _ _),
    hp _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    hp _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
    hq _ (Set.mem_insert _ _),hq _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  abel

#print axioms XuGap.Compose.collision_evaluated
end XuGap
