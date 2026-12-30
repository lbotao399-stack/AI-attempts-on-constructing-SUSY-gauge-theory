import PhysicalSector.GridPair
import PhysicalSector.RealChoice

/-! The real reading of the two entire integrals. A coefficient
independent of the coupling is allowed, as is the finite coefficient
of the trajectory itself. There is no complex zero-free assumption. -/
noncomputable section
open Filter Set GoT LatticeGap LatticeGap.Xi LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

structure Grids where
  lattice : ℕ → Geometry
  f : Test
  g : Test
  Z : ℕ → ℕ → ℝ → ℝ

variable {fam : CouplingFamily} (G : Grids) (u : Bare fam)

def Grids.numerator (i N : ℕ) (β : ℂ) : ℂ :=
  gridPair ((fam.tr fam.lo).size i N) (G.lattice N).n ((fam.tr fam.lo).a N) G.f G.g β

def Grids.denominator (i N : ℕ) (β : ℂ) : ℂ :=
  gridVac ((fam.tr fam.lo).size i N) (G.lattice N).n β

def Grids.reading (i N : ℕ) (x : ℝ) : ℝ :=
  (G.Z i N x)^2 * (G.numerator (fam := fam) i N (u.b i N x)).re /
    (G.denominator (fam := fam) i N (u.b i N x)).re

theorem Grids.positive (i N : ℕ) {x : ℝ} (hx : x ∈ fam.I) :
    0 < (G.denominator (fam := fam) i N (u.b i N x)).re := by
  rw [u.bare i N x hx]
  exact (grid_positive ((fam.tr fam.lo).lattice i N) (G.lattice N) _ ((fam.tr x).β_nonneg i N)).1

theorem Grids.derivatives (rate : CouplingRate u.disk) (i N : ℕ) {x : ℝ} (hx : x ∈ fam.I) :
    let p := G.numerator (fam := fam) i N
    let v := G.denominator (fam := fam) i N
    HasDerivAt (fun y : ℝ => (p (u.b i N y)).re)
      (deriv p (u.b i N x) * deriv (u.b i N) x).re x ∧
    HasDerivAt (fun y : ℝ => (v (u.b i N y)).re)
      (deriv v (u.b i N x) * deriv (u.b i N) x).re x := by
  intro p v
  have inside : (x : ℂ) ∈ Metric.ball (0 : ℂ) u.R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (u.lo.trans hx.1)]
    exact hx.2.trans_lt (u.hi.trans_lt (by linarith [u.pos]))
  obtain ⟨_, b⟩ := rate
  have hb : DifferentiableAt ℂ (u.b i N) (x : ℂ) :=
    (b i N).1.differentiableAt (Metric.isOpen_ball.mem_nhds inside)
  have h : Differentiable ℂ p ∧ Differentiable ℂ v := grid_entire _ _ _ _ _
  exact ⟨((h.1 _).hasDerivAt.comp _ hb.hasDerivAt).real_of_complex,
    ((h.2 _).hasDerivAt.comp _ hb.hasDerivAt).real_of_complex⟩

/-- The derivative numerator is kept together, including both
subtractions and the magnetic vacuum derivative. -/
def Grids.variation (i N : ℕ) (x : ℝ) : ℝ :=
  let p := G.numerator (fam := fam) i N
  let v := G.denominator (fam := fam) i N
  let z := G.Z i N
  let β := u.b i N x
  let t := deriv (u.b i N) x
  (2 * z x * deriv z x * (p β).re + (z x)^2 * (deriv p β * t).re) * (v β).re -
    (z x)^2 * (p β).re * (deriv v β * t).re

theorem Grids.derivative (rate : CouplingRate u.disk) (i N : ℕ) {x : ℝ} (hx : x ∈ fam.I)
    (hz : DifferentiableAt ℝ (G.Z i N) x) :
    HasDerivAt (G.reading u i N)
      (G.variation u i N x / (G.denominator (fam := fam) i N (u.b i N x)).re^2) x := by
  obtain ⟨a,b⟩ := G.derivatives u rate i N hx
  have h := (((hz.hasDerivAt.pow 2).mul a).div b (G.positive u i N hx).ne')
  simpa only [Grids.variation, Grids.reading, Nat.cast_ofNat, Nat.reduceSub, pow_one] using h

#print axioms PhysicalSector.Grids
#print axioms PhysicalSector.Grids.numerator
#print axioms PhysicalSector.Grids.denominator
#print axioms PhysicalSector.Grids.reading
#print axioms PhysicalSector.Grids.positive
#print axioms PhysicalSector.Grids.derivatives
#print axioms PhysicalSector.Grids.variation
#print axioms PhysicalSector.Grids.derivative
end PhysicalSector
