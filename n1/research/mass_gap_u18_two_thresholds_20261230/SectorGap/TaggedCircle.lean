import SectorGap.TaggedMotion

/-!
# The same physical circles on the original tagged quotient

The proof transports the line frame using the field equivalence.
The primitive functions, angles, physical positions and energy scale
are inherited without changing even a window.
-/

noncomputable section
open XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Tagged.Labels

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ (Bool × V)} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} (L : Labels C)

variable {s a d b : L.space} {u z : WeylPair} {x : Spatial}

theorem moving (m : MovingSite F x u z (L.equiv s) (L.equiv a) (L.equiv d) (L.equiv b)) :
    MovingSite L.points x u z s a d b := by
  refine ⟨L.single m.scalar,L.single m.current,L.single m.velocity,L.single m.primitive,
    L.equiv.injective ?_,L.equiv.injective ?_,L.equiv.injective ?_,L.equiv.injective ?_⟩
  · rw [L.right,map_zero,m.closed]
  · rw [L.right,L.direction,m.first]
  · rw [L.right,L.speed,m.along]
  · rw [L.speed,map_add,L.direction,L.right,m.curl]

theorem lowLine (m : LowLine C (L.equiv s) (L.equiv a) (L.equiv d) (L.equiv b)) :
    LowLine L.faithful s a d b :=
  ⟨L.low m.scalar,L.low m.current,L.low m.velocity,L.low m.primitive⟩

def frame (m : LineFrame C x u (L.equiv s) (L.equiv a) (L.equiv d) (L.equiv b)) :
    LineFrame L.faithful x u s a d b where
  v := m.v
  frame := m.frame
  y := m.y
  positions := m.positions
  f := L.equiv.symm m.f
  A := L.equiv.symm m.A
  D := L.equiv.symm m.D
  B := L.equiv.symm m.B
  lab := L.lowLine m.lab
  axes := L.lowLine (by simpa only [LinearEquiv.apply_symm_apply] using m.axes)
  scalar := L.turn (by simpa only [LinearEquiv.apply_symm_apply] using m.scalar)
  current := L.turn (by simpa only [LinearEquiv.apply_symm_apply] using m.current)
  velocity := L.turn (by simpa only [LinearEquiv.apply_symm_apply] using m.velocity)
  primitive := L.turn (by simpa only [LinearEquiv.apply_symm_apply] using m.primitive)

theorem line (x : Spatial) (s a : L.space) (c : ℝ) :
    L.faithful.lineW x s a 1 c = C.lineW x (L.equiv s) (L.equiv a) 1 c := by
  have e (w : L.space) : L.faithful.scaledPoint physicalUnit w =
      C.scaledPoint physicalUnit (L.equiv w) := by
    funext v
    rw [MultipletChart.scaledPoint,MultipletChart.scaledPoint,L.full]
  simp only [MultipletChart.lineW,MultipletChart.linePair,e]

def matched {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} (m : PhysicalMatch C x (L.equiv s) u z K) :
    PhysicalMatch L.faithful x s u z K where
  B := m.B
  Y := m.Y
  even := m.even
  high := m.high
  unit c hc := by rw [L.line,L.ray,m.unit c hc]

def circle {v : ℂ} {w : Momentum} (k : PhysicalCircle C v w) :
    PhysicalCircle L.faithful v w where
  x := k.x
  nonzero := k.nonzero
  vector := k.vector
  s := L.equiv.symm k.s
  f := L.equiv.symm k.f
  scalar := L.single (by simpa only [LinearEquiv.apply_symm_apply] using k.scalar)
  centered := L.center (by simpa only [LinearEquiv.apply_symm_apply] using k.centered)
  K := k.K
  data := by
    intro t ht hw
    obtain ⟨z,y,hz,m,⟨l⟩,⟨r⟩⟩ := k.data t ht hw
    refine ⟨z,L.equiv.symm y,hz,L.moving ?_,⟨L.frame ?_⟩,⟨L.matched ?_⟩⟩
    · simpa only [L.ray,L.oneForm,LinearEquiv.apply_symm_apply] using m
    · rw [L.ray,L.oneForm,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
      exact l
    · rw [LinearEquiv.apply_symm_apply]
      exact r

theorem circles {v : ℂ} (h : PhysicalCircles C v) : PhysicalCircles L.faithful v :=
  fun w hw ht => (h w hw ht).map L.circle

end SectorGap.Tagged.Labels

#print axioms SectorGap.Tagged.Labels.moving
#print axioms SectorGap.Tagged.Labels.lowLine
#print axioms SectorGap.Tagged.Labels.line
#print axioms SectorGap.Tagged.Labels.circles
#print axioms SectorGap.Tagged.Labels.frame
#print axioms SectorGap.Tagged.Labels.matched
#print axioms SectorGap.Tagged.Labels.circle
