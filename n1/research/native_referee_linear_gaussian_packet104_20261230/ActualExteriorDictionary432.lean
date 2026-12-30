import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualExteriorDictionary432
variable {I J K : Type*} [DecidableEq I] [Fintype J] [Fintype K]

/-- Complete records retain distinct actual occurrence names even if
their ordered exterior support agrees. Coefficient absolute sums
therefore happen before merging any numerically equal support. -/
def price (h : ℝ) (slots : J→Finset I) (c : J→ℂ) : ℝ :=
  ∑ j, ‖c j‖*h^(slots j).card

def prodSlots (s : J→Finset I) (t : K→Finset I) (p : J×K) : Finset I :=
  s p.1 ∪ t p.2

/-- The true fixed-order exterior multiplication sign σ on every
compatible actual record pair; collision of a slot gives exact zero. -/
def prodCoeff (s : J→Finset I) (t : K→Finset I)
    (σ : J→K→ℂ) (c : J→ℂ) (d : K→ℂ) (p : J×K) : ℂ :=
  if Disjoint (s p.1) (t p.2) then σ p.1 p.2*c p.1*d p.2 else 0

theorem product_dictionary_price (h : ℝ) (hh : 0≤h)
    (s : J→Finset I) (t : K→Finset I) (σ : J→K→ℂ)
    (hσ : ∀ j k, Disjoint (s j) (t k) → ‖σ j k‖≤1)
    (c : J→ℂ) (d : K→ℂ) :
    price h (prodSlots s t) (prodCoeff s t σ c d) ≤ price h s c * price h t d := by
  unfold price prodSlots prodCoeff
  calc
    _≤∑ p:J×K,(‖c p.1‖*h^(s p.1).card)*(‖d p.2‖*h^(t p.2).card) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hd : Disjoint (s p.1) (t p.2)
      · rw [if_pos hd,Finset.card_union_of_disjoint hd,pow_add,norm_mul,norm_mul]
        calc
          _≤((1*‖c p.1‖)*‖d p.2‖)*(h^(s p.1).card*h^(t p.2).card) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hσ _ _ hd) (norm_nonneg _))
                (norm_nonneg _)) (by positivity)
          _=_:=by ring
      · rw [if_neg hd]
        simp
        positivity
    _=_:=by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]

omit [DecidableEq I] in
/-- Retain the distinct two sets of actual records before combining
their support coefficients: exact additive complete dictionary cost. -/
theorem sum_dictionary_price (h : ℝ)
    (s : J→Finset I) (t : K→Finset I) (c : J→ℂ) (d : K→ℂ) :
    price h (Sum.elim s t) (Sum.elim c d)=price h s c+price h t d := by
  unfold price
  rw [Fintype.sum_sum_type]
  rfl

/-- A finite actual complete dictionary may have distinct occurrence
names with identical monomial support. Retain all of them. -/
structure RecordDict (I : Type*) where
  Name : Type
  finite : Fintype Name
  slots : Name→Finset I
  coeff : Name→ℂ

attribute [instance] RecordDict.finite

def RecordDict.cost (h : ℝ) (D : RecordDict I) : ℝ :=
  price h D.slots D.coeff

def RecordDict.add (A B : RecordDict I) : RecordDict I where
  Name := A.Name⊕B.Name
  finite := inferInstance
  slots := Sum.elim A.slots B.slots
  coeff := Sum.elim A.coeff B.coeff

def RecordDict.mul (σ : Finset I→Finset I→ℂ) (A B : RecordDict I) : RecordDict I where
  Name := A.Name×B.Name
  finite := inferInstance
  slots := prodSlots A.slots B.slots
  coeff := prodCoeff A.slots B.slots (fun j k=>σ (A.slots j) (B.slots k)) A.coeff B.coeff

omit [DecidableEq I] in
theorem RecordDict.cost_nonneg (h : ℝ) (hh : 0≤h) (D : RecordDict I) :
    0≤D.cost h := by
  unfold RecordDict.cost price
  exact Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (pow_nonneg hh _))

omit [DecidableEq I] in
theorem RecordDict.add_cost (h : ℝ) (A B : RecordDict I) :
    (A.add B).cost h=A.cost h+B.cost h :=
  sum_dictionary_price h A.slots B.slots A.coeff B.coeff

theorem RecordDict.mul_cost (h : ℝ) (hh : 0≤h)
    (σ : Finset I→Finset I→ℂ)
    (hσ : ∀ x y,Disjoint x y→‖σ x y‖≤1)
    (A B : RecordDict I) :
    (A.mul σ B).cost h≤A.cost h*B.cost h :=
  product_dictionary_price h hh A.slots B.slots
    (fun j k=>σ (A.slots j) (B.slots k)) (fun j k=>hσ (A.slots j) (B.slots k)) A.coeff B.coeff

/-- Literal five-term correction dictionary e^R(Af Ag+J)-Af0 Ag0.
Exp and ExpErr are the true finite regular exponential and its
nonconstant part supplied by original exterior series (not
arbitrary independent marked arrays). All support names retain
their exact product/additive occurrence provenance. -/
def pairCorrection (σ : Finset I→Finset I→ℂ)
    (Exp ExpErr Af0 Ag0 Df Dg Jpair : RecordDict I) : RecordDict I :=
  ((ExpErr.mul σ (Af0.mul σ Ag0)).add
    (Exp.mul σ ((((Df.mul σ Ag0).add (Af0.mul σ Dg)).add (Df.mul σ Dg)).add Jpair)))

/-- The exact complete correction dictionary cost from actual finite
root bounds. Exp and ExpErr bounds arise from the true unmarked
series; no hCoeff of this actual product is an input. -/
theorem pairCorrection_cost (σ : Finset I→Finset I→ℂ)
    (h : ℝ) (hh : 0≤h)
    (hσ : ∀ x y,Disjoint x y→‖σ x y‖≤1)
    (Exp ExpErr Af0 Ag0 Df Dg Jpair : RecordDict I)
    (r a e j : ℝ) (hr : 0≤r) (ha : 0≤a) (he : 0≤e) (_hj : 0≤j)
    (hExp : Exp.cost h≤Real.exp r)
    (hExpErr : ExpErr.cost h≤Real.exp r-1)
    (hAf : Af0.cost h≤a) (hAg : Ag0.cost h≤a)
    (hDf : Df.cost h≤e*a) (hDg : Dg.cost h≤e*a)
    (hJ : Jpair.cost h≤j) :
    (pairCorrection σ Exp ExpErr Af0 Ag0 Df Dg Jpair).cost h ≤
      (Real.exp r-1)*a^2+Real.exp r*((2*e+e^2)*a^2+j) := by
  have hn (D : RecordDict I) := D.cost_nonneg h hh
  have hprod (A B : RecordDict I) := RecordDict.mul_cost h hh σ hσ A B
  have h00 : (Af0.mul σ Ag0).cost h≤a^2 :=
    (hprod Af0 Ag0).trans (by simpa [pow_two] using mul_le_mul hAf hAg (hn Ag0) ha)
  have h10 : (Df.mul σ Ag0).cost h≤e*a*a :=
    (hprod Df Ag0).trans (mul_le_mul hDf hAg (hn Ag0) (by positivity))
  have h01 : (Af0.mul σ Dg).cost h≤a*(e*a) :=
    (hprod Af0 Dg).trans (mul_le_mul hAf hDg (hn Dg) ha)
  have h11 : (Df.mul σ Dg).cost h≤(e*a)*(e*a) :=
    (hprod Df Dg).trans (mul_le_mul hDf hDg (hn Dg) (by positivity))
  let Inner := (((Df.mul σ Ag0).add (Af0.mul σ Dg)).add (Df.mul σ Dg)).add Jpair
  have hInner : Inner.cost h≤(2*e+e^2)*a^2+j := by
    dsimp [Inner]
    simp only [RecordDict.add_cost]
    nlinarith
  have hE0 : 0≤Real.exp r-1 := by
    have q := Real.exp_le_exp.mpr hr
    simpa using sub_nonneg.mpr q
  have hLeft := (hprod ExpErr (Af0.mul σ Ag0)).trans
    (mul_le_mul hExpErr h00 (hn (Af0.mul σ Ag0)) hE0)
  have hRight := (hprod Exp Inner).trans
    (mul_le_mul hExp hInner (hn Inner) (Real.exp_pos _).le)
  unfold pairCorrection
  rw [RecordDict.add_cost]
  exact add_le_add hLeft hRight

/-- Exact physical root count n⁴ per singleton and n⁴ (not n⁸)
for the already connected two-label source. Four missing creations
supply n^-8. This exact identity keeps the real constants. -/
theorem physical_root_cancellation (n a₀ C Cj r e T : ℝ) (hn : 0<n) :
    n⁻¹^8*((Real.exp r-1)*(C*a₀^4*n^4)^2+
      Real.exp r*((2*e+e^2)*(C*a₀^4*n^4)^2+Cj*a₀^8*n^4*Real.exp (-T))) =
    a₀^8*(C^2*(Real.exp r-1)+Real.exp r*(C^2*(2*e+e^2)+Cj*n⁻¹^4*Real.exp (-T))) := by
  field_simp

end ActualExteriorDictionary432
#print axioms ActualExteriorDictionary432.product_dictionary_price
#print axioms ActualExteriorDictionary432.sum_dictionary_price

#print axioms ActualExteriorDictionary432.RecordDict.cost_nonneg
#print axioms ActualExteriorDictionary432.RecordDict.add_cost
#print axioms ActualExteriorDictionary432.RecordDict.mul_cost
#print axioms ActualExteriorDictionary432.pairCorrection_cost

#print axioms ActualExteriorDictionary432.physical_root_cancellation

