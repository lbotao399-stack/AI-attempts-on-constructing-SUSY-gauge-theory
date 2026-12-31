import SectorGap.ColumnTransport
import SectorGap.FluxWords

/-!
# Seven ordered measurements of the same current

All rows use the renormalization and contact convention of the box.
The outer index of the four-point row is conjugated. The two basis
labels occur with the very coefficients of the plateau current.
Each derivative is stripped of one inverse mesh.
-/

noncomputable section
open LatticeGap LatticeDag BoundsSplit ChargeCalibration
namespace SectorGap.FiniteCell

variable {tr : Trajectory}

/-- Two current directions and their conjugates. -/
structure Currents (X : FluxTest.Box tr) (p : Frame) (w : Direction) where
  unbarred : Fin 2 → Fin 4 → Fin 2 → Label
  barred : Fin 2 → Fin 4 → Fin 2 → Label
  same : ∀ ν α, ∑ j, column p w j • unbarred j ν α = X.U ν α
  dual : ∀ ν α, ∑ j, star (column p w j) • barred j ν α = X.Ub ν α

structure Divergence where
  coeff : ℂ
  spin : Fin 2
  f : GoT.Test
  outside : Mark

structure Derivative where
  coeff : ℂ
  coord : Fin 4
  left : Mark
  right : Mark

structure Nested where
  coeff : ℂ
  l : Mark
  r : Mark
  outer : Fin 2
  inner : Fin 2
  h : GoT.Test
  g : GoT.Test

structure Tests where
  m : ℕ
  n : ℕ
  k : ℕ
  conservation : Fin m → Divergence
  derivative : Fin n → Derivative
  contact : Fin k → Nested

variable {X : FluxTest.Box tr} {p : Frame} {w : Direction}
namespace Currents

def divWord (C : Currents X p w) (i N : ℕ) (u : Divergence) (j : Fin 2) :=
  u.coeff * ∑ ν, Ordered.wordO X.D.R X.D.z i N
    [(C.unbarred j ν u.spin, LatticeGap.Xi.partialT ν u.f), u.outside]

def rightWord (X : FluxTest.Box tr) (i N : ℕ) (u : Derivative) :=
  u.coeff * Ordered.wordO X.D.R X.D.z i N
    [u.left, (u.right.1, LatticeGap.Xi.partialT u.coord u.right.2)]

def nestedWord (C : Currents X p w) (i N : ℕ) (u : Nested) (j k : Fin 2) :=
  u.coeff * ∑ μ, ∑ ν, Ordered.wordO X.D.R X.D.z i N
    [u.l, (C.barred j μ u.outer, LatticeGap.Xi.partialT μ u.h),
      (C.unbarred k ν u.inner, LatticeGap.Xi.partialT ν u.g), u.r]

def pair (C : Currents X p w) (i N : ℕ) (t : Tests) (j k : Fin 2) : ℂ :=
  (p.r:ℂ)^2 * ∑ u, C.nestedWord i N (t.contact u) j k

def rows (C : Currents X p w) (i N : ℕ) (t : Tests) : ChargeCalibration.Readings :=
  ⟨(p.r:ℂ) * ∑ u, C.divWord i N (t.conservation u) 0,
   (p.r:ℂ) * ∑ u, C.divWord i N (t.conservation u) 1,
   (p.r:ℂ) * ∑ u, rightWord X i N (t.derivative u),
   C.pair i N t 0 0, C.pair i N t 0 1, C.pair i N t 1 0, C.pair i N t 1 1⟩

theorem contraction (C : Currents X p w) (i N : ℕ) (t : Tests) :
    ∑ j, ∑ k, star (column p w j) * column p w k * C.pair i N t j k =
    (p.Λ:ℂ)^2 * flux w (C.rows i N t) := by
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  change star ((p.Λ:ℂ) * w.σ) * ((p.Λ:ℂ) * w.σ) * _ +
    star ((p.Λ:ℂ) * w.σ) * ((p.Λ:ℂ) * w.τ) * _ +
    (star ((p.Λ:ℂ) * w.τ) * ((p.Λ:ℂ) * w.σ) * _ +
    star ((p.Λ:ℂ) * w.τ) * ((p.Λ:ℂ) * w.τ) * _) = _
  simp only [Complex.star_def,map_mul,Complex.conj_ofReal,flux,rows]
  ring

end Currents
end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.Currents.contraction
