import SectorGap.MeasuredChart
import XuGap.AnnularSums
import XuGap.SliceApproxLimit
import XuGap.UnitTurn
import XuGap.BothCircles

/-!
# Transport the actual circle witness, including both primitives

The scale factor for line products is the square, without conjugation.
The even and odd errors are transported with precisely that factor.
The reflection on the second sheet is performed by the native theorem.
-/

noncomputable section
open XuGap
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Units

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {q : ℂ} (hq : q ≠ 0)
    {x : Spatial} {s a d : V} {u z : WeylPair} {v : ℂ} {w : Momentum}
    {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {D : ℝ → H →L[ℂ] H}

theorem inner {r : ℝ} (h : InnerLimit Z r u D) (p : ℂ) :
    InnerLimit Z r u (p • D) := by
  have e (Q : ℝ → H →L[ℂ] H) : variationSlice Q (p • D) = p • variationSlice Q D := by
    funext c
    rw [variationSlice,Pi.smul_apply,Pi.smul_apply,variationSlice,map_smul]
  rw [InnerLimit,e,e]
  exact ⟨h.1.scale p,h.2.scale p⟩

def fixed (g : FixedPrimitive Z u D) (p : ℂ) : FixedPrimitive Z u (p • D) where
  v := g.v
  frame := g.frame
  r := g.r
  reference := p • g.reference
  original := CoherentSlice.scale (D := D) g.original p
  rotated := CoherentSlice.scale (D := g.reference) g.rotated p
  inner := inner g.inner p
  weight := g.weight.scale p

theorem center (h : C.Centered s d v) :
    (chart hq C).Centered (q • s) (q • d) (q * v) := by
  intro c hc
  change C.full (q • s) c = C.full (q • d) c + (q * v) • J.cut c
  rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,h _ hc,smul_add,smul_smul]

/-- Use the actual bilinear pair away from the diagonal. This step
does not distribute a limit over an unproved convergent sequence. -/
theorem product (C : MultipletChart Z F) (hx : x ≠ 0) (s a : V) (q : ℂ) (c : ℝ) :
    C.lineW x (q • s) (q • a) 1 c = q ^ 2 • C.lineW x s a 1 c := by
  have hx' : (1 : ℝ) • x ≠ (1 : ℝ) • (-x) := by
    rw [one_smul,one_smul]
    intro e
    have f : (2 : ℝ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
    exact hx ((smul_eq_zero.mp f).resolve_left two_ne_zero)
  rw [C.lineW_eq hx',C.lineW_eq hx']
  simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_smul,pow_two,smul_add]

def matched (hq : q ≠ 0) (hx : x ≠ 0) (t : PhysicalMatch C x s u z K) :
    PhysicalMatch (chart hq C) x (q • s) u z (q^2 • K) where
  B := q^2 • t.B
  Y := q^2 • t.Y
  even := fixed t.even _
  high := (oddPrimitives Z).smul_mem _ t.high
  unit := by
    intro c hc
    rw [ray hq]
    change C.lineW x (q • s) (q • F.rayCurrent u) 1 c = _
    rw [product C hx,t.unit c hc]
    simp only [LinearMap.smul_apply,Pi.smul_apply,map_smul,smul_add]

def circle (hq : q ≠ 0) (k : PhysicalCircle C v w) :
    PhysicalCircle (chart hq C) (q * v) w where
  x := k.x
  nonzero := k.nonzero
  vector := k.vector
  s := q • k.s
  f := q • k.f
  scalar := k.scalar.scale q
  centered := center hq k.centered
  K := q^2 • k.K
  data := by
    intro t ht hw
    obtain ⟨z,b,hz,m,⟨l⟩,⟨r⟩⟩ := k.data t ht hw
    refine ⟨z,q • b,hz,?_⟩
    rw [ray hq,form hq]
    exact ⟨moving hq m,⟨line hq l⟩,⟨matched hq k.nonzero r⟩⟩

theorem circles (g : PhysicalCircles C v) : PhysicalCircles (chart hq C) (q * v) := by
  intro w hw ht
  obtain ⟨k⟩ := g w hw ht
  exact ⟨circle hq k⟩

end SectorGap.Units

#print axioms SectorGap.Units.fixed
#print axioms SectorGap.Units.center
#print axioms SectorGap.Units.product
#print axioms SectorGap.Units.matched
#print axioms SectorGap.Units.circles
