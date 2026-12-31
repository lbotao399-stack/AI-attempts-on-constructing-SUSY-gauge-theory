import BoundaryWords.SiteMirror

/-! Form the powers of the scalar jet from the exact finite one-point readings. Covariance gives the derivative signs at the same coefficients. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i N : ℕ} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {tr : Trajectory} {a β m : ℝ} {x y : Site n} {P Q : Raw}
variable {D : Notes tr} {V : Label} {z : Constants}
variable {R : Renormalization tr} {M : ℕ → ℝ}
variable {γ : List (Fin 4)} {r : ℕ}

theorem point_zero (a β m : ℝ) (x : Site n) : pointValue a β m x 0 = 0 := by
  simpa using point_sm a β m x 0 0

def exactNumbers (R : Renormalization tr) : Constants :=
  fun i N V => (R.ren i N V).mapRange
    (pointValue (tr.a N) (tr.β i N) (tr.m i N) (0 : Site (tr.size i N)))
    (point_zero _ _ _ _)

theorem numbers_at (R : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4))
    (x : Site (tr.size i N)) :
    exactNumbers R i N V γ =
      pointValue (tr.a N) (tr.β i N) (tr.m i N) x (R.ren i N V γ) :=
  point_site _ _ _ 0 x _

theorem numbers_support (R : Renormalization tr) (i N : ℕ) (V : Label) :
    (exactNumbers R i N V).support ⊆ (R.ren i N V).support := by
  intro γ h
  rw [Finsupp.mem_support_iff] at *
  exact fun e => h (by rw [numbers_at R i N V γ 0,e,point_zero])

theorem numbers_reflect (h : Covariant R) (μ : Fin 4) (i N : ℕ) (V : Label)
    (γ : List (Fin 4)) :
    exactNumbers R i N (lrefl μ V) γ = LatticeDag.Symmetry.sign μ γ * star (exactNumbers R i N V γ) := by
  have q := congrArg (fun F : Fam => F i N γ) (h.refl μ V)
  change R.ren i N (lrefl μ V) γ =
    LatticeDag.Symmetry.sign μ γ • LatticeDag.Symmetry.refl μ (R.ren i N V γ) at q
  rw [numbers_at _ _ _ _ _ 0,numbers_at R i N V γ 0,q,point_sm,point_mirror (tr.lattice i N).even]

#print axioms BoundaryWords.point_zero
#print axioms BoundaryWords.exactNumbers
#print axioms BoundaryWords.numbers_at
#print axioms BoundaryWords.numbers_support
#print axioms BoundaryWords.numbers_reflect

end BoundaryWords
end
