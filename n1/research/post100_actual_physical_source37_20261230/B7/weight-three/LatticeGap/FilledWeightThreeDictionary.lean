import LatticeGap.FilledCenteredEvaluator
import XuGap.ActualFilledCenteredCharge948

/-! Actual bare weight-three color-singlet dictionary: the original
undifferentiated spin slots, fixed U01 fine charge contact, and the exact
physical dimension factor. The true selected numerical six-component inverse
column supplies coefficients; these identities do not choose or refit them. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightThree
open FilledCentered
variable {n : ℕ} [NeZero n]

def unitRow (x : Site n) (α : Fin 4) (c : Fin 3) : NativeRow n :=
  (1 : Op n) (x,α,c)

def pairRaw (α β : Fin 4) (c : Fin 3) : Raw :=
  word [(.gluino [] α,c),(.gluino [] β,c)]

def singletRaw (α β : Fin 4) : Raw := ∑ c : Fin 3, pairRaw α β c

/-- Actual native color/site diagonal inverse contact, at the two slots of
one undifferentiated color-singlet bilinear. -/
theorem unitContact (x : Site n) (α β : Fin 4) (c : Fin 3) :
    fineContact (unitRow x α c) (unitRow x β c) = -chargeSpin α β := by
  unfold unitRow fineContact XuGap.ActualFilledCenteredNative948.fineContact
  simp [Matrix.one_apply,charge,liftSpin,Finset.sum_ite_eq']
  rw [Finset.sum_eq_single (x,α,c)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- Exact bare pair row of the draft Raw carrier, before scalar centering. -/
theorem pairRaw_ordinary (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (α β : Fin 4) (c : Fin 3) :
    polyAt a U x (pairRaw α β c) =
      (((a ^ (-(3:ℝ)) : ℝ) : ℂ)) • (row (unitRow x α c) * row (unitRow x β c)) := by
  unfold pairRaw word
  simp [polyAt, factorAt, spinDiffs, unitRow, Letter.weight,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [← Real.rpow_add ha]
  norm_num

/-- The actual known ordinary/centered contact correction for weight three.
It is a gauge-independent scalar in exactly this undifferentiated case. -/
theorem pairRaw_centered (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (α β : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (pairRaw α β c) =
      polyAt a U x (pairRaw α β c) +
        algebraMap ℂ (Obs n) (((a ^ (-(3:ℝ)) : ℝ) : ℂ) * (-chargeSpin α β)) := by
  rw [pairRaw_ordinary a ha, pairRaw, centeredPolyAt_monomial]
  unfold centeredWordAt
  simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Letter.weight,List.length_nil,mul_zero,add_zero,List.prod_cons,List.prod_nil,
    gaugeFactor,mul_one,List.filterMap_cons,List.filterMap_nil,spinFactor,
    Option.some.injEq]
  norm_num
  change (((a ^ (-(3:ℝ)) : ℝ) : ℂ)) •
      ordinaryCentered [unitRow x α c,unitRow x β c] = _
  rw [ordinaryCentered_pair,unitContact,smul_add, Algebra.smul_def]
  rw [Algebra.smul_def]
  simp only [Algebra.smul_def,map_neg,mul_neg]
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (Obs n)]
  rfl

theorem singletRaw_centered (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (α β : Fin 4) :
    centeredPolyAt a U x (singletRaw α β) =
      polyAt a U x (singletRaw α β) +
        algebraMap ℂ (Obs n) ((3:ℂ) * ((a ^ (-(3:ℝ)) : ℝ) : ℂ) * (-chargeSpin α β)) := by
  simp only [singletRaw,map_sum,pairRaw_centered _ ha,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp [Algebra.smul_def, ← map_mul, mul_assoc]
  have h3 : (algebraMap ℂ (Obs n)) (3:ℂ) = (3:Obs n) := map_ofNat _ 3
  rw [← h3, ← map_mul]

/-- Six ordered spin antisymmetric coordinates of the actual weight-three
singlet. No arbitrary other field or lower-dimensional mixing label. -/
abbrev PairIndex := { p : Fin 4 × Fin 4 // p.1 < p.2 }

/-- Actual numerical inverse columns in the original increasing chronological
order, multiplied backwards exactly as Products(3) / Columns(7). -/
def orderedInverse (xs : List (Matrix PairIndex PairIndex ℂ)) : Matrix PairIndex PairIndex ℂ :=
  xs.reverse.prod

/-- The exact dimension-three dictionary coefficient of the actual selected
inverse-column list. It is not a refit: the caller must supply the genuine
matrices M_l^{-1} on the fixed actual trajectory. -/
def selectedCoefficients (aN ar hN hr : ℝ)
    (xs : List (Matrix PairIndex PairIndex ℂ)) (v : PairIndex → ℂ) : PairIndex → ℂ :=
  ((((aN/ar)^3*(hr/hN)^2 : ℝ) : ℂ)) • (orderedInverse xs *ᵥ v)

/-- Literal Raw polynomial for this numerical six-component column. -/
def selectedRaw (z : PairIndex → ℂ) : Raw :=
  ∑ p, z p • singletRaw p.val.1 p.val.2

/-- Numerical scalar of the actual selected column, summed after applying
its literal six-component coefficients. -/
def selectedContact (a : ℝ) (z : PairIndex → ℂ) : ℂ :=
  ∑ p, z p * ((3:ℂ) * ((a ^ (-(3:ℝ)) : ℝ) : ℂ) * (-chargeSpin p.val.1 p.val.2))

theorem selectedRaw_centered (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (z : PairIndex → ℂ) :
    centeredPolyAt a U x (selectedRaw z) =
      polyAt a U x (selectedRaw z) + algebraMap ℂ (Obs n) (selectedContact a z) := by
  simp only [selectedRaw, selectedContact,map_sum,map_smul, singletRaw_centered _ ha,
    smul_add,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp [Algebra.smul_def, ← map_mul]

/-- Exact primary bare coefficient read before conversion from physical
weight three. This is a_r^4 L_{N,r}(a_r^{-3}h_r^2 v) h_N^{-2}. -/
def primaryRawCoefficients (aN ar hN hr : ℝ)
    (xs : List (Matrix PairIndex PairIndex ℂ)) (v : PairIndex → ℂ) : PairIndex → ℂ :=
  ((ar^4*(aN/ar)^4*(1/ar^3)*hr^2*(1/hN^2) : ℝ) : ℂ) •
    (orderedInverse xs *ᵥ v)

theorem selectedCoeff_physical (aN ar hN hr : ℝ) (har : ar ≠ 0) (hhN : hN ≠ 0)
    (xs : List (Matrix PairIndex PairIndex ℂ)) (v : PairIndex → ℂ) :
    primaryRawCoefficients aN ar hN hr xs v =
      (aN:ℂ) • selectedCoefficients aN ar hN hr xs v := by
  unfold primaryRawCoefficients selectedCoefficients
  rw [smul_smul]
  congr 1
  have h : ar^4*(aN/ar)^4*(1/ar^3)*hr^2*(1/hN^2) =
      aN*((aN/ar)^3*(hr/hN)^2) := by field_simp; ring
  exact_mod_cast h

/-- Actual microscopic smear with the genuine site profile read. The
coefficient column z is the one above when generated from the physical fit. -/
def ordinarySmear (a : ℝ) (U : Config n) (f : Site n → ℂ)
    (z : PairIndex → ℂ) : Obs n :=
  ∑ x, (((a^4 : ℝ):ℂ)*f x) • polyAt a U x (selectedRaw z)

def centeredSmear (a : ℝ) (U : Config n) (f : Site n → ℂ)
    (z : PairIndex → ℂ) : Obs n :=
  ∑ x, (((a^4 : ℝ):ℂ)*f x) • centeredPolyAt a U x (selectedRaw z)

def smearContact (a : ℝ) (f : Site n → ℂ) (z : PairIndex → ℂ) : ℂ :=
  ∑ x, (((a^4 : ℝ):ℂ)*f x)*selectedContact a z

theorem smear_identity (a : ℝ) (ha : 0 < a) (U : Config n)
    (f : Site n → ℂ) (z : PairIndex → ℂ) :
    centeredSmear a U f z = ordinarySmear a U f z + algebraMap ℂ (Obs n) (smearContact a f z) := by
  simp only [centeredSmear,ordinarySmear,smearContact,selectedRaw_centered _ ha,
    smul_add,Finset.sum_add_distrib,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp [Algebra.smul_def, ← map_mul]

#print axioms unitContact
#print axioms pairRaw_ordinary
#print axioms pairRaw_centered
#print axioms singletRaw_centered
#print axioms selectedRaw_centered
#print axioms selectedCoeff_physical
#print axioms smear_identity
end LatticeGap.FilledWeightThree
end
