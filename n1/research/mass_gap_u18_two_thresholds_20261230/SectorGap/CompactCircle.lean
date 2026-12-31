import SectorGap.Continuum

/-!
# The original physical circles on the compact chart

The point matrices and boosts are unchanged. The only test-dependent
obligations in these witnesses are parity equations, which restrict
to the compact real subfamily.
-/

noncomputable section
open GoT GoT.Ward XuGap
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Continuum
open CompactChart

variable {T : Theory} (A : Continuum T) (h : SYM T)
    {p : Bool} {s a d b : Lab T} {x : Spatial} {u z : WeylPair} {Δ : ℝ}

theorem low_component (v : LowComponent A.M.C p s Δ) :
    LowComponent (chart A.M h) p s Δ :=
  ⟨A.restrict_parity h v.parity,v.weight,v.low⟩

theorem low_line (v : LowLine A.M.C s a d b) : LowLine (chart A.M h) s a d b :=
  ⟨A.low_component h v.scalar,A.low_component h v.current,
   A.low_component h v.velocity,A.low_component h v.primitive⟩

theorem moving (v : MovingSite A.M.F x u z s a d b) :
    MovingSite (fields A.M h) x u z s a d b :=
  ⟨fun t => v.scalar t.val,fun t => v.current t.val,
   fun t => v.velocity t.val,fun t => v.primitive t.val,
   v.closed,v.first,v.along,v.curl⟩

def line (v : LineFrame A.M.C x u s a d b) :
    LineFrame (chart A.M h) x u s a d b where
  v := v.v
  frame := v.frame
  y := v.y
  positions := v.positions
  f := v.f
  A := v.A
  D := v.D
  B := v.B
  lab := A.low_line h v.lab
  axes := A.low_line h v.axes
  scalar := v.scalar
  current := v.current
  velocity := v.velocity
  primitive := v.primitive

def physical {K : WeylPair →ₗ[ℂ] ℝ → T.H →L[ℂ] T.H}
    (v : PhysicalMatch A.M.C x s u z K) :
    PhysicalMatch (chart A.M h) x s u z K where
  B := v.B
  Y := v.Y
  even := v.even
  high := v.high
  unit := v.unit

def circle {v : ℂ} {w : Momentum} (k : PhysicalCircle A.M.C v w) :
    PhysicalCircle (chart A.M h) v w where
  x := k.x
  nonzero := k.nonzero
  vector := k.vector
  s := k.s
  f := k.f
  scalar t := k.scalar t.val
  centered := k.centered
  K := k.K
  data := by
    intro u hu hw
    obtain ⟨z,b,hz,m,⟨l⟩,⟨r⟩⟩ := k.data u hu hw
    exact ⟨z,b,hz,A.moving h m,⟨A.line h l⟩,⟨A.physical h r⟩⟩

theorem compact_circles :
    PhysicalCircles (chart A.M h) ((chart A.M h).mean A.M.s) := by
  intro w hw ht
  obtain ⟨k⟩ := A.circles w hw ht
  exact ⟨A.circle h k⟩

end SectorGap.Continuum

#print axioms SectorGap.Continuum.low_component
#print axioms SectorGap.Continuum.line
#print axioms SectorGap.Continuum.compact_circles
