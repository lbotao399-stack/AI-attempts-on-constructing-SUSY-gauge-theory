import LocalBounds.RayLimit
/-! Read point coefficients directly at the observation band.
The vector-valued finite parts of the two segment words have
independent recovery maps. No common restoring exponent is needed. -/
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

variable [NormedSpace ℝ O] [CompleteSpace O]

def Compose.bandGradient (K : UnitGradient D S P E) (F : FinitePart)
    (j : V →ₗ[ℂ] H) (recover : E →L[ℂ] H) : Z →ₗ[ℂ] H :=
  j.comp (S.fundamental K.v + K.angular F) +
    recover.toLinearMap.comp (integratedLinear F K.ray K.lin K.hlin)

omit [NormedSpace ℝ H] [CompleteSpace H] in
theorem Compose.band_gradient_apply (K : UnitGradient D S P E) (F : FinitePart)
    (j : V →ₗ[ℂ] H) (recover : E →L[ℂ] H) (z : Z) :
    bandGradient K F j recover z =
      j (S.fundamental K.v z + K.angular F z) + recover ((K.ray z).integrated F) := rfl

theorem Compose.split_collision (M : WilsonWord O)
    (j : V →ₗ[ℂ] H) (r : E →L[ℂ] H) (s : O →L[ℂ] H) (p q : H →L[ℂ] H)
    (f n m : ℝ → H) {X : H}
    (small : Tendsto (fun t => f t - j (localExpansion C.U G.U u (D.ev K.w) t)) atTop (𝓝 0))
    (hp : ∀ x ∈ ({S.fundamental K.v z, K.angular F z, g.higher K.v} : Set V),
      j (R.along u x) = p (j x))
    (hq : ∀ x ∈ ({C.primitive, G.primitive F K.w} : Set V),
      j (R.q x) = q (j x))
    (hn : ∀ t, 0 ≤ t → r ((K.ray z).field t) = n t)
    (hm : ∀ t, 0 ≤ t → s (M.field t) = m t)
    (integral : ∀ b, 0 ≤ b → X = f b +
      (p (∫ t in (0:ℝ)..b, n t) + q (∫ t in (0:ℝ)..b, m t))) :
    X = p (bandGradient K F j r z) +
      q (j (C.primitive + G.primitive F K.w) + s (M.integrated F)) +
      p (j (g.higher K.v)) ∧ S.High (g.higher K.v) := by
  refine ⟨?_,g.high K.v⟩
  have hG : G.U.part F (D.ev K.w) =
      R.along u (K.angular F z) + R.q (G.primitive F K.w) :=
    G.displacement F K.w K.L K.hL
  rw [split_initial F (K.ray z) M r s p q f n m
    (angular_limit F C.U G.U u (D.ev K.w) j f small) hn hm integral,
    C.identity,hG,band_gradient_apply]
  simp only [map_add,hp _ (Set.mem_insert _ _),
    hp _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    hp _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
    hq _ (Set.mem_insert _ _),hq _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  abel

#print axioms XuGap.Compose.band_gradient_apply
#print axioms XuGap.Compose.split_collision
end XuGap
