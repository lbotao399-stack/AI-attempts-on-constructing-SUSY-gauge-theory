import LocalBounds.CollisionStart

/-!
# Weak finite part of the outgoing word, weighted radial primitives

Only the integrated primitives require a weighted norm. For the unvaried
product it suffices to identify the finite part after continuous tests
on the observed band.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits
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

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [CompleteSpace H]

theorem weak_initial (F : FinitePart) (N M : WilsonWord E)
    (read : E →L[ℂ] H) (p q : H →L[ℂ] H)
    (f n m : ℝ → H) {X V : H} (hf : F.HasValue f V)
    (hn : ∀ t, 0 ≤ t → read (N.field t) = n t)
    (hm : ∀ t, 0 ≤ t → read (M.field t) = m t)
    (integral : ∀ b, 0 ≤ b → X = f b +
      (p (∫ t in (0:ℝ)..b, n t) + q (∫ t in (0:ℝ)..b, m t))) :
    X = V + (p (read (N.integrated F)) + q (read (M.integrated F))) := by
  have hN := (radial_evaluation F N read hn).map p
  have hM := (radial_evaluation F M read hm).map q
  refine (F.constant _).unique ((hf.add (hN.add hM)).congr ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact (integral b hb).symm

theorem weak_collision (M : WilsonWord E)
    (j : V →ₗ[ℂ] H) (read : E →L[ℂ] H) (p q : H →L[ℂ] H)
    (f n m : ℝ → H) {X : H}
    (hf : F.HasValue f (j (meanComponent F C.U u + G.U.part F (D.ev K.w))))
    (hp : ∀ x ∈ ({S.fundamental K.v z, K.angular F z, g.higher K.v} : Set V),
      j (R.along u x) = p (read (K.i x)))
    (hq : ∀ x ∈ ({C.primitive, G.primitive F K.w} : Set V),
      j (R.q x) = q (read (K.i x)))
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
  rw [weak_initial F (K.ray z) M read p q f n m hf hn hm integral,C.identity,hG,K.apply]
  simp only [map_add,hp _ (Set.mem_insert _ _),
    hp _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    hp _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
    hq _ (Set.mem_insert _ _),hq _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  abel

#print axioms XuGap.EnergyUnits.weak_initial
#print axioms XuGap.EnergyUnits.weak_collision
end EnergyUnits
end XuGap
