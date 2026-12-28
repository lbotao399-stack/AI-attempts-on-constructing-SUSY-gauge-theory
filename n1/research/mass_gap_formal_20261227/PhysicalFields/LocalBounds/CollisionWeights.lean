import LocalBounds.ReadCollision
/-!
# Parity, localization and boost weight of the explicit primitive

The site labels here use positive velocity at both sites. The opposite
velocity of the second site appears as a minus before s b and a plus
between the two odd products. It must not be applied a second time.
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

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {D' : Region E}

def Compose.signedProduct (t : ℝ) (a : TwoSites D' X) :=
  (halfDistance (-t) : ℂ) •
    (a.D.pair (a.b 0) (a.s 1) - a.D.pair (a.s 0) (a.b 1) +
     (a.D.pair (a.e 0) (a.a 1) + a.D.pair (a.a 0) (a.e 1)))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Compose.admissible_scalar {x : E} (h : D'.Admissible x) (c : ℂ) :
    D'.Admissible (c • x) := by
  refine ⟨fun l hl => ?_,?_,fun t => ?_⟩
  · rw [map_smul,h.1 l hl,smul_zero]
  · rw [map_smul,h.2.1]
  · rw [map_smul,h.2.2,smul_comm]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Compose.signed_admissible (t : ℝ) (a : TwoSites D' X) :
    D'.Admissible (signedProduct t a) := by
  unfold signedProduct
  rw [sub_eq_add_neg]
  apply admissible_scalar
  exact D'.add
    (D'.add (a.D.product (a.hb 0) (a.hs 1) (by norm_num) (by norm_num))
      (Region.neg (a.D.product (a.hs 0) (a.hb 1) (by norm_num) (by norm_num))))
    (D'.add (a.D.product (a.he 0) (a.ha 1) (by norm_num) (by norm_num))
      (a.D.product (a.ha 0) (a.he 1) (by norm_num) (by norm_num)))

theorem Compose.collision_weights (M : WilsonWord E)
    (hc : ∀ x ∈ ({C.primitive, G.primitive F K.w} : Set V),
      D'.Local (K.i x) ∧ D'.parity (K.i x) = K.i (L.parity x) ∧
      ∀ t, D'.boost t (K.i x) = K.i (L.act t x))
    (hpar : ∀ b k, L.parity (G.M.field b k) = G.M.field b k)
    (hstab : ∀ t, ∃ (T' : Module.End ℂ B) (R' R'' : Module.End ℂ A),
      (∀ b, D.d (T' b) = R' (D.d b)) ∧
      (∀ b, D.d (LinearMap.adjoint T' b) = R'' (D.d b)) ∧ R' (D.ev K.w) = D.ev K.w ∧
      ∀ b k, L.act t (G.M.field b k) = (Real.exp (t*2) : ℂ) • G.M.field (T' b) k)
    (hm : ∀ t, 0 ≤ t → ∃ a : TwoSites D' X, M.field t = signedProduct t a) :
    D'.Admissible (collisionEven C G M) ∧ S.High (g.higher K.v) := by
  have h₀ := hc C.primitive (by simp)
  have h₁ := hc (G.primitive F K.w) (by simp)
  have hw := G.point_weights F K.w L hpar hstab
  refine ⟨D'.add (D'.add
    (D'.point L K.i _ h₀.1 h₀.2.1 h₀.2.2 C.weights.1 C.weights.2)
    (D'.point L K.i _ h₁.1 h₁.2.1 h₁.2.2 hw.1 hw.2)) (D'.radial F M ?_),g.high K.v⟩
  intro t ht
  obtain ⟨a,h⟩ := hm t ht
  rw [h]
  exact signed_admissible t a

#print axioms XuGap.Compose.admissible_scalar
#print axioms XuGap.Compose.signed_admissible
#print axioms XuGap.Compose.collision_weights
end XuGap
