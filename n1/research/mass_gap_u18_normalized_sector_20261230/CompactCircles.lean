import PhysicalSector.CompactChart

/-! Same circles, including both parities, the high primitive, all
energy bounds and all points of every moving line. -/
noncomputable section
open GoT GoT.Ward XuGap
namespace PhysicalSector

variable {T : Theory} {M : Model T} (h : SYM T)
  {p : Bool} {v s a d b : Lab T} {Δ : ℝ} {x : Spatial} {u z : WeylPair}

theorem compact_low (r : LowComponent M.C p v Δ) :
    LowComponent (compact_chart M h) p v Δ := by
  refine ⟨⟨fun f => r.parity.1 f.1, ?_⟩, r.weight, r.low⟩
  intro f c
  rw [compact_read M h p f c]
  exact r.parity.2 f c

theorem compact_line (r : LowLine M.C s a d b) :
    LowLine (compact_chart M h) s a d b :=
  ⟨compact_low h r.scalar, compact_low h r.current,
    compact_low h r.velocity, compact_low h r.primitive⟩

def compact_frame (h : SYM T) (L : LineFrame M.C x u s a d b) :
    LineFrame (compact_chart M h) x u s a d b :=
  ⟨L.v, L.frame, L.y, L.positions, L.f, L.A, L.D, L.B, compact_line h L.lab,
    compact_line h L.axes, L.scalar, L.current, L.velocity, L.primitive⟩

theorem compact_moving (r : MovingSite M.F x u z s a d b) :
    MovingSite (compact_fields M h) x u z s a d b :=
  ⟨fun f => r.scalar f.1, fun f => r.current f.1, fun f => r.velocity f.1,
    fun f => r.primitive f.1, r.closed, r.first, r.along, r.curl⟩

theorem compact_circles {c : ℂ} (k : PhysicalCircles M.C c) :
    PhysicalCircles (compact_chart M h) c := by
  intro w hw e
  obtain ⟨r⟩ := k w hw e
  refine ⟨⟨r.x, r.nonzero, r.vector, r.s, r.f, fun f => r.scalar f.1, r.centered, r.K, ?_⟩⟩
  intro t ht g
  obtain ⟨y, B, hy, m, ⟨L⟩, ⟨q⟩⟩ := r.data t ht g
  exact ⟨y, B, hy, compact_moving h m, ⟨compact_frame h L⟩, ⟨⟨q.B, q.Y, q.even, q.high, q.unit⟩⟩⟩

#print axioms PhysicalSector.compact_low
#print axioms PhysicalSector.compact_line
#print axioms PhysicalSector.compact_frame
#print axioms PhysicalSector.compact_moving
#print axioms PhysicalSector.compact_circles
end PhysicalSector
