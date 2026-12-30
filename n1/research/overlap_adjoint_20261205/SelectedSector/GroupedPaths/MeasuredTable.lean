import GroupedPaths.MeasuredTransfer

/-! Measurability of the exact ordered contraction, its same-list continuation and the original exterior coefficient, without a choice of paths at the field. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open Matrix MeasureTheory
open scoped Matrix
variable {Ω l m n : Type} [MeasurableSpace Ω]
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948 ActualWickTablePolynomial851

variable {F G : Type} [Fintype F] [DecidableEq F]
    {Pplus J₀ Pminus P₁ M : Ω → Matrix F F ℂ} {Ep : Ω → Matrix G F ℂ} {Eh : Ω → Matrix F G ℂ}

structure MeasuredInput (Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ) : Prop where
  plus : MeasurableEntries Pplus
  spin : MeasurableEntries J₀
  minus : MeasurableEntries Pminus
  occ : MeasurableEntries P₁

variable (d : MeasuredInput Pplus J₀ Pminus P₁)
include d in
theorem MeasuredInput.arguments :
    MeasurableEntries (fun x => actualCreation (Pplus x) (J₀ x) (P₁ x)) ∧
    MeasurableEntries (fun x => actualRemoval (Pminus x) (P₁ x)) := by
  have o := MeasurableEntries.const (Ω := Ω) (0 : Matrix F F ℂ)
  have i := MeasurableEntries.const (Ω := Ω) (1 : Matrix F F ℂ)
  exact ⟨(d.plus.mul d.spin).transpose.cols (((i.sub d.occ).cols o).cols (i.cols o)),
    d.minus.rows ((o.rows d.occ.adjoint).rows (o.rows i))⟩

include d in
theorem MeasuredInput.open_end (hp : MeasurableEntries Ep) (hh : MeasurableEntries Eh) :
    MeasurableEntries (fun x => physicalOpen (Pplus x) (J₀ x) (Pminus x) (P₁ x) (Ep x) (Eh x)) :=
  (hp.mul d.arguments.1).transpose.cols (d.arguments.2.mul hh)

include d in
theorem MeasuredInput.pair (h : MeasurableEntries M) :
    MeasurableEntries (fun x => physicalPair (Pplus x) (J₀ x) (Pminus x) (P₁ x) (M x)) := by
  obtain ⟨u,v⟩ := d.arguments
  have e := ((v.mul h).mul u).transpose.add
    ((v.mul ((MeasurableEntries.const 1).sub h)).mul u)
  intro i j
  by_cases s : actualSide i = actualSide j
  · simp only [physicalPair, continuedPair, if_pos s]
    exact ((e i j).sub (e j i)).div_const _
  · simp only [physicalPair, continuedPair, if_neg s]
    exact e i j

theorem measured_word [Fintype n] [LinearOrder n] {k : ℕ}
    {A : Ω → Matrix m n ℂ} {B : Ω → Matrix m m ℂ}
    (a : MeasurableEntries A) (b : MeasurableEntries B) (key : Fin k ↪ m)
    (w : ℝ) (out : Finset n) : Measurable (fun x => wordRead (A x) (B x) key w out) := by
  have r := actualTableReadContinuous (T := (Fin k → n → ℂ) × (Fin k → Fin k → ℂ))
    (fun _ : Fin k => (Finset.univ : Finset n).toList)
    Prod.fst Prod.snd (List.finRange k) out
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  have u : Measurable (fun x i y => A x (key i) y) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (a (key i)))
  have v : Measurable (fun x i j => B x (key i) (key j)/(w : ℂ)^2) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => (b _ _).div_const _))
  have m := r.measurable.comp (u.prodMk v)
  simp only [Function.comp_def] at m
  unfold wordRead
  exact m

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.MeasuredInput
#print axioms XuGap.GroupedPaths.MeasuredInput.arguments
#print axioms XuGap.GroupedPaths.MeasuredInput.open_end
#print axioms XuGap.GroupedPaths.MeasuredInput.pair
#print axioms XuGap.GroupedPaths.measured_word
