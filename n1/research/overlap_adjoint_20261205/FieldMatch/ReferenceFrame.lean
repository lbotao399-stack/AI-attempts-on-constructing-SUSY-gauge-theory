import ReferenceMean

/-!
# Unite the finite angular mean with the first descendant

The choice of the reference primitive precedes every directional
gradient and all its projections. The input identity on U is tested at
nonzero separation only.
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
namespace EnergyUnits

variable {Ω A B I V Z E T W J : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V Z}
  {R : RotationFields V} {A' : RotationTests T} {φ : T →ₗ[ℂ] V →ₗ[ℂ] W} {z : Z}
  {fp : FinitePart}

def ReferenceMean.gradient (a : ReferenceMean S P fp) (K : UnitGradient D S P E) :
    UnitGradient D S P E := { K with v := a.v }

structure FrameData (a : ReferenceMean S P fp)
    (g : DottedFrame S z R.q) (u : Fin 2 → ℂ) (C : PointBoost R.q)
    (shell : RotationShell R A' φ J) where
  U : Fin 2 → AngularWord P Unit
  invariant : g.act (S.q a.v) = S.q a.v
  Q : I → I
  L : Fin 2 → I → I
  move_q : ∀ j x, P.eval j (R.q x) = P.eval (Q j) x
  move_p : ∀ i j x, P.eval j (R.p i x) = P.eval (L i j) x
  descent : ∀ i j, (U i).test () (Q j) =ᶠ[atTop] a.Φ.test () (L i j)
  constant : ∀ i, R.p i a.one = 0
  t : Fin 2 → ℂ
  nonzero : ∀ i, t i ≠ 0
  spin_U : ∀ i, shell.rotation ((U i).part fp ()) = t i • (U i).part fp ()
  spin_Y : ∀ i, shell.rotation (R.p i (g.Y a.v)) = t i • R.p i (g.Y a.v)
  weight_U : C.Weight (3/2) (meanComponent fp U u)
  odd_U : C.parity (meanComponent fp U u) = -meanComponent fp U u
  weight_Y : C.Weight (1/2) (g.Y a.v)
  odd_Y : C.parity (g.Y a.v) = -g.Y a.v
  derivative : ∀ s x, C.act s (R.along u x) =
    (Real.exp s : ℂ) • R.along u (C.act s x)
  even_p : ∀ x, C.parity (R.along u x) = R.along u (C.parity x)

variable {a : ReferenceMean S P fp} {g : DottedFrame S z R.q}
    {u : Fin 2 → ℂ} {C : PointBoost R.q} {shell : RotationShell R A' φ J}
    (h : FrameData a g u C shell) (K : UnitGradient D S P E)

def FrameData.collision (h : FrameData a g u C shell) (K : UnitGradient D S P E) :
    CollisionDescent (a.gradient K) fp g u C shell where
  Φ := a.Φ
  U := h.U
  one := a.one
  ξ := a.ξ
  scalar := a.scalar
  target := by rw [a.scalar,a.target]
  invariant := by rw [a.scalar,h.invariant]
  Q := h.Q
  L := h.L
  move_q := h.move_q
  move_p := h.move_p
  descent := h.descent
  constant := h.constant
  t := h.t
  nonzero := h.nonzero
  spin_U := h.spin_U
  spin_Y := h.spin_Y
  weight_U := h.weight_U
  odd_U := h.odd_U
  weight_Y := h.weight_Y
  odd_Y := h.odd_Y
  derivative := h.derivative
  even_p := h.even_p

theorem FrameData.projected (h : FrameData a g u C shell) (K : UnitGradient D S P E) :
    meanComponent fp h.U u =
      R.along u (S.fundamental a.v z) + R.q (h.collision K).primitive +
      R.along u (g.higher a.v) :=
  (h.collision K).identity

#print axioms XuGap.EnergyUnits.FrameData.projected
end EnergyUnits
end XuGap
