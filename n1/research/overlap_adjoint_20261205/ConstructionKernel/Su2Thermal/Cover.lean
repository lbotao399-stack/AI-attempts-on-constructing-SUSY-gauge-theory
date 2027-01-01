import Su2Thermal.Dress

/-! Only spatial directions are bounded. Time stays on the integer cover.
Equality of periods is built into agreesIn. Changing a representative
can flip one sign, but its product with the other lift is independent of
the spatial period on the common support. -/

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxData.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}

abbrev CoverSite := Fin 4 → ℤ

abbrev CoverSlot := CoverSite × Fin 4 × Fin 3

def inCube (d : ℕ) (x : CoverSite) := ∀ j, j ≠ 3 → |x j| ≤ (d:ℤ)

def projectSite (n : Shape) (x : CoverSite) : Site n :=
  (cls n.space (x 0),cls n.space (x 1),cls n.space (x 2),cls n.time (x 3))

def projectSlot (n : Shape) (i : CoverSlot) : Slot n :=
  (projectSite n i.1,i.2)

def liftSign (n : Shape) (x : CoverSite) : ℂ :=
  ∏ j, turnSign (axis n j) (x j) 0

def boxRow (n : Shape) (i : CoverSlot) : Test (Slot n) :=
  Pi.single (projectSlot n i) (liftSign n i.1)

def agreesIn (d : ℕ) {n l : Shape} (U : Config n) (V : Config l) :=
  n.time = l.time ∧ ∀ x, inCube d x → ∀ j, U (projectSite n x,j) = V (projectSite l x,j)

abbrev BoxScalar := ∀ r : FixedRegulator, r.gaugeConfig → ℂ

abbrev BoxVector := ∀ r : FixedRegulator, SourceRow r

abbrev BoxTest := ∀ r : FixedRegulator, SourcePolynomial r

def cylinder (d : ℕ) (c : BoxScalar) : Prop :=
  ∀ (r s : FixedRegulator), 2*d < r.geometry.n.space → 2*d < s.geometry.n.space →
    ∀ (U : r.gaugeConfig) (V : s.gaugeConfig), agreesIn d U V → c r U = c s V

inductive boxVector (d : ℕ) : BoxVector → Prop where
  | basis (i : CoverSlot) (hi : inCube d i.1) :
    boxVector d (fun r _ => boxRow r.geometry.n i)
  | zero : boxVector d 0
  | add {v w} : boxVector d v → boxVector d w → boxVector d (v+w)
  | smul {c : BoxScalar} {v} : cylinder d c → boxVector d v →
    boxVector d (fun r U => c r U • v r U)

inductive boxTest (d : ℕ) : BoxTest → Prop where
  | word {k : ℕ} (c : BoxScalar) (v : Fin k → BoxVector) (hc : cylinder d c)
      (hv : ∀ j, boxVector d (v j)) :
    boxTest d (fun r => insertion r (c r) (fun U j => v j r U))
  | zero : boxTest d 0
  | add {X Y} : boxTest d X → boxTest d Y → boxTest d (X+Y)

open Classical in

def bridgeEntry (d : ℕ) (n l : Shape) (j : Slot n) : Test (Slot l) :=
  if h : ∃ i : CoverSlot, inCube d i.1 ∧ projectSlot n i = j then
    liftSign n h.choose.1 • boxRow l h.choose else 0

def bridgeRow (d : ℕ) (n l : Shape) :
    Test (Slot n) →ₗ[ℂ] Test (Slot l) :=
  Matrix.vecMulLinear (Matrix.of (bridgeEntry d n l))

abbrev BoxMatrix := ∀ r : FixedRegulator, r.gaugeConfig → Op r.geometry.n

def boxRange (b : ℕ) (A : BoxMatrix) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃u : BoxVector⦄, boxVector d u →
    boxVector (d+b) (fun r U => u r U ᵥ* A r U)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxSite.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}

theorem project_coord (x : CoverSite) (j : Fin 4) :
    coord (projectSite n x) j = cls (axis n j) (x j) := by
  fin_cases j <;> rfl

theorem inCube.mono (hx : inCube d x) (h : d ≤ b) : inCube b x :=
  fun j hj => (hx j hj).trans (Int.ofNat_le.mpr h)

theorem inCube.add (hx : inCube d x) (hy : inCube b y) : inCube (d+b) (x+y) := by
  intro j hj
  rw [Pi.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hx j hj) (hy j hj))

theorem inCube.neg (hx : inCube d x) : inCube d (-x) := by
  intro j hj
  simpa only [Pi.neg_apply,abs_neg] using hx j hj

theorem agreesIn.mono {U : Config n} {V : Config l} (h : agreesIn b U V)
    (hd : d ≤ b) : agreesIn d U V :=
  ⟨h.1,fun z hz => h.2 z (hz.mono hd)⟩

theorem same_modulus {p q : ℕ} [NeZero p] [NeZero q] {i j : ℤ}
    (hp : p = q) (h : cls p i = cls p j) : cls q i = cls q j := by
  subst q
  exact h

theorem same_turn {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p = q) (i : ℤ) : turnSign p i 0 = turnSign q i 0 := by
  subst q
  rfl

theorem project_spatial (hn : 2*d < n.space) (hx : inCube d x) (hy : inCube d y)
    (h : projectSite n x = projectSite n y) (j : Fin 4) (hj : j ≠ 3) : x j = y j := by
  have hc := congrArg (fun z => coord z j) h
  dsimp only at hc
  rw [project_coord,project_coord] at hc
  have hc := same_modulus (q:=n.space) (by simp [axis,hj]) hc
  have he : cls n.space (x j + d) = cls n.space (y j + d) := by rw [cls_add,cls_add,hc]
  have ha := congrArg (fun i : Fin n.space => (i.val : ℤ)) he
  dsimp only at ha
  rw [cls_value,cls_value] at ha
  have hx' := abs_le.mp (hx j hj)
  have hy' := abs_le.mp (hy j hj)
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at ha
  omega

theorem project_change (hn : 2*d < n.space) (ht : n.time = l.time)
    (hx : inCube d x) (hy : inCube d y) (h : projectSite n x = projectSite n y) :
    projectSite l x = projectSite l y := by
  apply site_ext
  intro j
  rw [project_coord,project_coord]
  by_cases hj : j = 3
  · subst j
    change cls l.time (x 3) = cls l.time (y 3)
    apply same_modulus ht
    exact congrArg (fun z : Site n => z.2.2.2) h
  · rw [project_spatial hn hx hy h j hj]

theorem sign_change (hn : 2*d < n.space) (ht : n.time = l.time)
    (hx : inCube d x) (hy : inCube d y) (h : projectSite n x = projectSite n y) :
    liftSign n x * liftSign n y = liftSign l x * liftSign l y := by
  simp only [liftSign,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = 3
  · subst j
    exact congrArg₂ (· * ·) (same_turn (p:=axis n 3) (q:=axis l 3) ht _) (same_turn (p:=axis n 3) (q:=axis l 3) ht _)
  · rw [project_spatial hn hx hy h j hj,turnSign_sq,turnSign_sq]

theorem project_translate (x y : CoverSite) :
    (translate (n:=n) y).site (projectSite n x) = projectSite n (x+y) := by
  apply site_ext
  intro j
  change coord (shiftSite y (projectSite n x)) j = _
  rw [coord_shift,project_coord,project_coord,Pi.add_apply,cls_add]

theorem sign_sq (n : Shape) (x : CoverSite) : liftSign n x * liftSign n x = 1 := by
  rw [liftSign,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ => turnSign_sq _ _

theorem sign_star (n : Shape) (x : CoverSite) : star (liftSign n x) = liftSign n x := by
  simp only [liftSign,star_prod,turnSign_star]

theorem sign_translate (n : Shape) (x y : CoverSite) :
    liftSign n (x+y) = liftSign n x * (translate y).sgn (projectSite n x) := by
  simp only [liftSign,translate_sgn,Pi.add_apply,turn_add,zero_add,project_coord,
    Finset.prod_mul_distrib]

theorem sign_abs (n : Shape) (x : CoverSite) : ‖liftSign n x‖ = 1 := by
  have h := congrArg norm (sign_sq n x)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (liftSign n x)]

end Thermal.Su2Construction
end
end
