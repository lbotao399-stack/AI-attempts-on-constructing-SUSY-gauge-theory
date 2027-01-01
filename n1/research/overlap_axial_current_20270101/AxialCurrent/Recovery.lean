import AxialCurrent.Before
import AxialCurrent.Active
import AxialCurrent.Mirror
import AxialCurrent.Moving

/-! Recover the undotted equation with the same real coefficient. The frame belongs to the original theory. Only the numerical parameters change. -/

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

variable {T : Theory} {F : Frame freeM T} {a : ℝ}

theorem recover_first (fr : F.Free3) (sep : Separates T) (hf : Fields T)
    (hr : Relativity T) (inj : FieldInjective T) (cs : CurrentSpinT T)
    (sp : ChargeSpinT T) (mir : MirrorT T)
    (ss : ∀ V, T.star (T.star V) = V)
    (ps : ∀ V, T.par (T.star V) = T.star (T.par V))
    (sv : ∀ i V, T.star (T.δ i V) = T.δb i (T.star (T.par V)))
    (act : ∃ α V, T.δ α V ≠ 0 ∨ T.δb α V ≠ 0)
    (u : T.par T.φ = T.φ) (v : T.par T.φb = T.φb)
    (fixed : ∀ g, T.rot g T.φb = T.φb)
    (live : (∀ μ, T.der μ T.φ = 0) → (∀ μ, T.der μ T.φb = 0) → False)
    (φb : T.φb ∈ T.dim 6) (rd : ∀ μ, T.R μ ∈ T.dim 6)
    (d : ∀ i k, ∀ V ∈ T.dim k, T.δ i V ∈ T.dim (k+1) ∧ T.δb i V ∈ T.dim (k+1))
    (ca : ChargeActionT (withNumbers T a 0 0)) (al : LabelAlgebraT (withNumbers T a 0 0))
    (low : LowJ T) (h : TwoT (withNumbers T a 0 0)) :
    ∃ r : ℂ, ThreeT (withNumbers T a r 0) := by
  let U := withNumbers T a 0 0
  have su : ChargeSpinT U := ⟨sp.spin,sp.spinb⟩
  have m : MirrorT U := ⟨mir.φ,mir.R,mir.J,mir.Θ⟩
  have pos := scale_pos (T := U) { hf with } { hr with } inj su ca al act
  have law := lamb_spin sp fixed
  have n : T.lamb 1 ≠ 0 := physical_active (T := U) al pos m h.chiral ss sv u v law live
  have rel : MirrorLaw U := mirrored (T := U) { hf with } inj m h ss cs.par.1 ps sv
  have spin : AnswerSpin T := answer_spin (T := U) sep ca ⟨cs.J,cs.Jb⟩ su al h rel
  have close : T.δb 1 (answer T 1 1 1) = 0 := closed_top (T := U) sep ca su al h rel spin
  have lvl (i) : answer T 1 1 i ∈ T.dim 7 :=
    sub_mem (d i 6 _ (LatticeDag.Charges.bi_mem _ rd _ _)).1
      (LatticeDag.Charges.bi_mem _ (fun μ => low μ i) _ _)
  have z := weight_zero fr (lvl 1) (top_weights spin).1 (top_weights spin).2 close
  obtain ⟨r,w⟩ := first_law fr spin z (lvl 0) law (d 1 6 _ φb).2 n
  exact ⟨r,h.chiral,w,h.δbJ⟩

end AxialCurrent

#print axioms AxialCurrent.recover_first
