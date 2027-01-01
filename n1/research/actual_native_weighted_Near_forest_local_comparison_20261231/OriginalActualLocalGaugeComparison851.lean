import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

noncomputable section
namespace XuGap.ActualLocalGaugeComparison851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
abbrev Mode := Fin 4 × Fin 3
abbrev Key := {p : Finset Mode × Finset Mode × Finset Mode //
  p.1.card = p.2.1.card}
abbrev Term (n:ℕ) := ℂ × List (Slot n ⊕ Slot n)

def modeEnum (A:Finset Mode) (i:Fin A.card):Mode :=
  ((Fintype.equivFin (↑A : Type)).symm (Fin.cast (by simp) i)).val

def localO (r:SU2) (a b:Mode):ℂ :=
  if a.1=b.1 then (adjColor r a.2 b.2:ℂ) else 0

def localMinor (r:SU2)(k:Key) : Matrix (Fin k.1.1.card) (Fin k.1.1.card) ℂ :=
  fun i j=> localO (r⁻¹) (modeEnum k.1.1 i)
    (modeEnum k.1.2.1 (Fin.cast k.2 j))

def localSlot {n:ℕ}(x:Site n)(a:Mode):Slot n:=(x,a.1,a.2)

def creators {n:ℕ}(x:Site n)(A:Finset Mode):List (Slot n ⊕ Slot n):=
  List.ofFn fun i:Fin A.card=>Sum.inl (localSlot x (modeEnum A i))

def removers {n:ℕ}(x:Site n)(B:Finset Mode):List (Slot n ⊕ Slot n):=
  (List.ofFn fun i:Fin B.card=>Sum.inr (localSlot x (modeEnum B i))).reverse

def vacuumWord {n:ℕ}(x:Site n)(C:Finset Mode):List (Slot n ⊕ Slot n):=
  List.ofFn fun i : Fin (2*C.card) =>
    let j : Fin C.card := ⟨i.val/2, by omega⟩
    if i.val%2=0 then Sum.inl (localSlot x (modeEnum C j)) else Sum.inr (localSlot x (modeEnum C j))

def localTerm {n:ℕ}(x:Site n)(r:SU2)(k:Key):Term n:=
  ((-1:ℂ)^k.1.2.2.card*(localMinor r k).det,
    creators x k.1.1++vacuumWord x k.1.2.2++removers x k.1.2.1)

/-- True fixed complete roster including zero terms; do not delete when
relative r=1 merely at base point of a held derivative. -/
def localTerms {n:ℕ}(x:Site n)(r:SU2):List (Term n):=
  (Finset.univ:Finset Key).toList.map (localTerm x r)

theorem key_card : Fintype.card Key ≤ 8^12 := by
  classical
  calc
    Fintype.card Key ≤ Fintype.card (Finset Mode × Finset Mode × Finset Mode) :=
      Fintype.card_subtype_le _
    _ = 8^12 := by simp [Mode,Fintype.card_finset]

theorem localTerms_count {n:ℕ}(x:Site n)(r:SU2):
    (localTerms x r).length ≤ 8^12 := by
  simpa [localTerms] using key_card

theorem mode_card_le(A:Finset Mode):A.card≤12 := by
  have h:=Finset.card_le_univ A
  simpa [Mode] using h

-- Native entry bound via physical adjoint_unitaryL. Expand the three
-- real-square terms in (b,b) entry, then fin_cases a,b and nlinarith.
theorem adjColor_norm_le_one (r:SU2)(a b:Fin 3):
    ‖(adjColor r a b:ℂ)‖ ≤ 1 := by
  have h:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℂ => (M b b).re)
    (adjoint_unitaryL r)
  simp [Matrix.mul_apply,Matrix.star_apply,adMatrix,Fin.sum_univ_three,
    Complex.mul_re,Complex.add_re] at h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  have h0 : (adjColor r 0 b)^2 ≤ 1 := by
    nlinarith only [h, sq_nonneg (adjColor r 1 b), sq_nonneg (adjColor r 2 b)]
  have h1 : (adjColor r 1 b)^2 ≤ 1 := by
    nlinarith only [h, sq_nonneg (adjColor r 0 b), sq_nonneg (adjColor r 2 b)]
  have h2 : (adjColor r 2 b)^2 ≤ 1 := by
    nlinarith only [h, sq_nonneg (adjColor r 0 b), sq_nonneg (adjColor r 1 b)]
  have ha : (adjColor r a b)^2 ≤ 1 := by
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
  constructor <;> nlinarith only [ha, sq_nonneg (adjColor r a b + 1), sq_nonneg (adjColor r a b - 1)]

theorem localO_norm_le_one(r:SU2)(a b:Mode):‖localO r a b‖≤1 := by
  unfold localO
  split
  · exact adjColor_norm_le_one r _ _
  · simp

-- Leibniz bound; stronger Hadamard <=1 not needed for finite seed price.
theorem localMinor_norm_le (r:SU2)(k:Key):
    ‖(localMinor r k).det‖ ≤ (Nat.factorial 12:ℝ) := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k.1.1.card),
        ‖(((Equiv.Perm.sign σ : ℤ):ℂ) *
          ∏ i, localMinor r k (σ i) i)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k.1.1.card), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro σ hs
      rw [norm_mul]
      have hsign : ‖((Equiv.Perm.sign σ : ℤ):ℂ)‖=1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [hsign,one_mul,norm_prod]
      exact Finset.prod_le_one (fun _ _=>norm_nonneg _) (fun _ _=>localO_norm_le_one _ _ _)
    _ = (Nat.factorial k.1.1.card:ℝ) := by simp [Fintype.card_perm]
    _ ≤ _ := by exact_mod_cast Nat.factorial_le (mode_card_le k.1.1)

theorem vacuumWord_length {n:ℕ}(x:Site n)(C:Finset Mode):
    (vacuumWord x C).length=2*C.card := by
  simp [vacuumWord]

theorem localTerm_length {n:ℕ}(x:Site n)(r:SU2)(k:Key):
    (localTerm x r k).2.length≤48 := by
  simp only [localTerm,List.length_append,creators,removers,List.length_reverse,
    List.length_ofFn,vacuumWord_length]
  have ha:=mode_card_le k.1.1
  have hb:=mode_card_le k.1.2.1
  have hc:=mode_card_le k.1.2.2
  omega

theorem localTerm_coeff {n:ℕ}(x:Site n)(r:SU2)(k:Key):
    ‖(localTerm x r k).1‖≤(Nat.factorial 12:ℝ) := by
  simpa [localTerm,norm_mul,norm_pow] using localMinor_norm_le r k
end XuGap.ActualLocalGaugeComparison851

#print axioms XuGap.ActualLocalGaugeComparison851.key_card
#print axioms XuGap.ActualLocalGaugeComparison851.localTerms_count
#print axioms XuGap.ActualLocalGaugeComparison851.adjColor_norm_le_one
#print axioms XuGap.ActualLocalGaugeComparison851.localMinor_norm_le
#print axioms XuGap.ActualLocalGaugeComparison851.vacuumWord_length
#print axioms XuGap.ActualLocalGaugeComparison851.localTerm_length
#print axioms XuGap.ActualLocalGaugeComparison851.localTerm_coeff
