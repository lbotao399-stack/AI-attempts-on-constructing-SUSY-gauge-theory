import XuGap.PointMultiplet

/-!
# Changing the units of the chiral pair

The tagged fields and the physical currents do not change. A nonzero
multiple of the chiral field has the inverse anomaly coefficient, the
same full anomaly with its offset, and a correspondingly scaled
primitive of the curl. These facts are needed for a measured scalar
which has not been normalized in advance.
-/

noncomputable section
open XuGap
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Units

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {S : Superalgebra D}
  {V τ : Type} [AddCommGroup V] [Module ℂ V] {q : ℂ}

theorem cancel (hq : q ≠ 0) (c z : ℂ) (X : Module.End ℂ D) :
    anomaly (c / q) z (q • X) = anomaly c z X := by
  simp only [anomaly,smul_smul,div_mul_cancel₀ _ hq]

theorem coefficient (hq : q ≠ 0) (c : ℂ) :
    -1 / (2 * (c / q)) = q * (-1 / (2 * c)) := by
  by_cases h : c = 0
  · simp [h]
  field_simp <;> ring

def current (hq : q ≠ 0) (F : FZ S) : FZ S where
  cX := F.cX / q
  nonzero := div_ne_zero F.nonzero hq
  offset := F.offset
  scalar := q • F.scalar
  scalarStar := conj q • F.scalarStar
  adjoint := by
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,F.adjoint x y]
  J := F.J
  reality := F.reality
  chiral := by
    intro i
    rw [map_smul,F.chiral,smul_zero]
  constraint := by
    intro i
    rw [cancel hq]
    exact F.constraint i

theorem anomaly_fixed (hq : q ≠ 0) (F : FZ S) :
    anomaly (current hq F).cX (current hq F).offset (current hq F).scalar =
      anomaly F.cX F.offset F.scalar := cancel hq _ _ _

theorem adjoint_fixed (hq : q ≠ 0) (F : FZ S) :
    anomaly (conj (current hq F).cX) (conj (current hq F).offset) (current hq F).scalarStar =
      anomaly (conj F.cX) (conj F.offset) F.scalarStar := by
  change anomaly (conj (F.cX / q)) _ (conj q • F.scalarStar) = _
  rw [map_div₀]
  exact cancel (show conj q ≠ 0 by intro h; apply hq; simpa using congrArg conj h) _ _ _

theorem first (hq : q ≠ 0) (F : FZ S) (i j : Fin 2) :
    (current hq F).a i j = q • F.a i j := by
  change (-1 / (2 * (F.cX / q))) • S.dotted 0 false (F.J i j) =
    q • ((-1 / (2 * F.cX)) • S.dotted 0 false (F.J i j))
  rw [coefficient hq,smul_smul]

theorem curl (hq : q ≠ 0) (F : FZ S) :
    (current hq F).curl = q • F.curl := by
  simp only [FZ.curl,first,map_smul,smul_sub]

def multiplet (hq : q ≠ 0) (F : PointMultiplet S V τ) : PointMultiplet S V τ where
  fz t := current hq (F.fz t)
  cX := F.cX / q
  common t := congrArg (· / q) (F.common t)
  smear := F.smear
  detects := F.detects
  Q := F.Q
  bar := F.bar
  deriv := F.deriv
  hQ := F.hQ
  hbar := F.hbar
  hd := F.hd
  J := F.J
  X := F.X
  Xstar := F.Xstar
  Bstar := q • F.Bstar
  hJ := F.hJ
  hX := by
    intro t p
    rw [anomaly_fixed]
    exact F.hX t p
  hStar := by
    intro t p
    rw [adjoint_fixed]
    exact F.hStar t p
  hEven := by
    intro t
    rw [map_smul,F.hEven,smul_zero]
  curl := by
    intro t
    rw [curl,F.curl,map_smul,map_smul]

end SectorGap.Units

#print axioms SectorGap.Units.anomaly_fixed
#print axioms SectorGap.Units.adjoint_fixed
#print axioms SectorGap.Units.curl
#print axioms SectorGap.Units.multiplet
