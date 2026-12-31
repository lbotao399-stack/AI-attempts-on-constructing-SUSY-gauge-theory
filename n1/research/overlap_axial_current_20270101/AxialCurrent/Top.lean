import AxialCurrent.WeightZero
import AxialCurrent.Polarize

/-! The barred variation kills each vacuum test of the symmetric part. Transport the whole family before applying orbit separation. -/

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

theorem silence (ca : ChargeActionT T) (al : LabelAlgebraT T)
    (h : TwoT T) (m : MirrorLaw T) (g : Test) (k l : Fin 2) (x y : ℂ) :
    state T g (T.δb l (part T k x y)) = 0 := by
  let w (l : Fin 2) (V : T.L) := state T g (T.δb l V)
  let U := answer T 0 k 0
  let V := answer T 1 k 0 + answer T 0 k 1
  let W := answer T 1 k 1
  have z := polarize (w 0 U) (w 0 V) (w 0 W) (w 1 U) (w 1 V) (w 1 W) (by
    intro a b'
    have p := diagonal ca al h m k g a b'
    rw [b,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply] at p
    simpa only [part,LinearMap.add_apply,LinearMap.smul_apply,state,w,U,V,W,
      map_add,map_smul] using p)
  have e : w l U = 0 ∧ w l V = 0 ∧ w l W = 0 := by
    fin_cases l
    · exact z.1
    · exact z.2
  have t : state T g (T.δb l (part T k x y)) =
      x^2 • w l U + (x*y) • w l V + y^2 • w l W := by
    simp only [w,U,V,W,part,state,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply]
  rw [t,e.1,e.2.1,e.2.2,smul_zero,smul_zero,smul_zero,zero_add,zero_add]

theorem closed_top (sep : Separates T) (ca : ChargeActionT T)
    (sp : ChargeSpinT T) (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T)
    (spin : AnswerSpin T) : T.δb 1 (answer T 1 1 1) = 0 := by
  apply sep
  rintro ⟨A,B⟩ g
  have z := silence ca al h m g
  unfold state at z
  simp only [sp.spinb,row spin,map_sum,map_add,map_smul,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,z,smul_zero,add_zero,Finset.sum_const_zero]

theorem top_zero {F : Frame freeM T} (f : F.Free3) (sep : Separates T) (ca : ChargeActionT T)
    (sp : ChargeSpinT T) (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T)
    (spin : AnswerSpin T) (low : LowJ T)
    (rd : ∀ μ, T.R μ ∈ T.dim 6) (qd : ∀ X ∈ T.dim 6, T.δ 1 X ∈ T.dim 7) :
    answer T 1 1 1 = 0 := by
  refine weight_zero f ?_ (top_weights spin).1 (top_weights spin).2
    (closed_top sep ca sp al h m spin)
  exact sub_mem (qd _ (LatticeDag.Charges.bi_mem _ rd _ _))
    (LatticeDag.Charges.bi_mem _ (fun μ => low μ 1) _ _)

end AxialCurrent

#print axioms AxialCurrent.silence
#print axioms AxialCurrent.closed_top
#print axioms AxialCurrent.top_zero
