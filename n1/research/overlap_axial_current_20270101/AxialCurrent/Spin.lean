import AxialCurrent.Project

/-! The variation of R has the current spin even before establishing the vector law of R. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
namespace AxialCurrent

variable {T : Theory}

def AnswerSpin (T : Theory) : Prop :=
  ∀ (A B : SL2) j k i, T.rot (A,B) (answer T j k i) =
    ∑ a, ∑ b, ∑ c, ((A⁻¹).1 i a * ((A⁻¹).1 j b * (B⁻¹).1 k c)) • answer T b c a

theorem answer_spin (sep : Separates T) (ca : ChargeActionT T)
    (cs : CurrentSpinT T) (sp : ChargeSpinT T) (al : LabelAlgebraT T)
    (h : TwoT T) (m : MirrorLaw T) : AnswerSpin T := by
  intro A B j k i
  have z (u) := killed sep ca sp (mix_defect cs sp al h m A B j k) u
  have e (u) :
      T.δ u (T.rot (A,B) (T.bi T.R j k)) =
        T.δ u (∑ b, ∑ c, ((A⁻¹).1 j b * (B⁻¹).1 k c) • T.bi T.R b c) :=
    sub_eq_zero.mp ((map_sub (T.δ u) _ _).symm.trans (z u))
  simp only [answer,map_sub,sp.spin,e,TraceSpin.j,MassScalar.tensor_action cs,
    map_sum,map_smul,Finset.smul_sum,smul_smul,smul_sub,Finset.sum_sub_distrib]

def part (T : Theory) (k : Fin 2) (x y : ℂ) :=
  x ^ 2 • answer T 0 k 0 + (x*y) • (answer T 1 k 0 + answer T 0 k 1) +
    y ^ 2 • answer T 1 k 1

theorem row (s : AnswerSpin T) (A B : SL2) :
    T.rot (A,B) (answer T 1 1 1) =
      (B⁻¹).1 1 0 • part T 0 ((A⁻¹).1 1 0) ((A⁻¹).1 1 1) +
      (B⁻¹).1 1 1 • part T 1 ((A⁻¹).1 1 0) ((A⁻¹).1 1 1) := by
  rw [s]
  simp only [Fin.sum_univ_two,part]
  module

theorem top_weights (s : AnswerSpin T) :
    (∀ z : ℂˣ, T.rot (Sl2.dg z,1) (answer T 1 1 1) = (z:ℂ)^2 • answer T 1 1 1) ∧
    ∀ z : ℂˣ, T.rot (1,Sl2.dg z) (answer T 1 1 1) = (z:ℂ) • answer T 1 1 1 := by
  constructor <;> intro z <;> rw [row s] <;> simp only [LatticeDag.Ring.inv_dg] <;>
    simp [part,Matrix.one_apply]

end AxialCurrent

#print axioms AxialCurrent.answer_spin
#print axioms AxialCurrent.row
#print axioms AxialCurrent.top_weights
