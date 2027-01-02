import ActualBufferedSubst432
import ActualBufferedVolumeLetter432
import ActualBufferedCarrierShoulder432
/-! Actual original projected carrier mark, all Fine parities.
Same literal Grasp/glyph, chart and sewn U, original relative
normalization and scalar density. Narrow client of original
Buffered.Through equations, with BaseL's actual used fields
separate from its full legacy structure. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.Rush YM.CF.Drapes YM.CF.Vault YM.CF.Buffered YM.CF.Buffered.Advance YM.Tree YM.Lattice YM.RG YM.Wilson MeasureTheory Matrix Finset
open Reed (Fine think)
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {M H B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable (P:Grasp Y B e)(G:Ratio (Scree.mid M B) (Scree.mid H B))
local notation "Nc"=>Scree.mid M B
local notation "Nf"=>Scree.mid H B
theorem actualBufferedCarrierThrough432(x:nomA M H B)(R:Male)(hG:G.count=L)
    (hP:P.roundZ≤(Nc).val)(hx:JointB G x e)(he:0<e)(Q:Op SU.Slot)(hQ:star Q=Q)(hw:Odd G.count.val)
    {S:Finset (Single Nc)}{b:Bool}{A:FC (Single Nc)}
    (hA:Fine (Tset Nc) S b A)(v:Phys Nf):
    acts A (Scree.NativeVolume432.placeOp (j:=j) G Q R x v)=
      Scree.NativeVolume432.placeOp (j:=j) G Q R x (acts (subF G j Q R hw x A) v):=by
  let L:=actualPaperNativeOriginalScaleZCLM432 Nc Q
  -- Exact original placeOp is linear (same hoist/fire/scale).
  let K:Phys Nf→L[ℂ]Phys Nc:=L.comp
    ((actualPaperNativeOriginalFireCLM432 (YM.CF.Vault.Thread j) G R (unionP x)).comp
      (hoist (switchG G).symm.toEmbedding ∅))
  have hK(y:Phys Nf):K y=Scree.NativeVolume432.placeOp (j:=j) G Q R x y:=rfl
  simp_rw [←hK]
  induction hA generalizing v with
  | empty=>rw [map_zero,act_zero,act_zero,map_zero]
  | one=>rw [sub_one];simp
  | seed i u=>
    by_cases hi:i∈Tset Nc
    · rw [show (think (Tset Nc)).term i=put i from if_pos hi,←create_put,
        sub_create _ _ _ _ _ _ (within_basis _ _ hi),hK,hK]
      exact Scree.NativeVolume432.letter_p G x R hG hP hx he Q _ ((touchP _).symm ▸ within_basis _ _ hi) _
    · rw [show (think (Tset Nc)).term i= -takeF i from if_neg hi,←remove_take,map_neg,act_neg,act_neg,map_neg,
        sub_remove _ _ _ _ _ _ (within_basis _ _ (mem_compl.mpr hi)),hK,hK]
      exact congrArg Neg.neg (Scree.NativeVolume432.letter_r (j:=j) G x R hG ho Q hQ _
        ((touchP _).symm ▸ within_compl.mp (within_basis _ _ (mem_compl.mpr hi))) _)
  | add _ _ ih it=>rw [map_add,act_add,act_add,map_add,ih,it]
  | scale _ _ ih=>rw [map_smul,act_smul,act_smul,map_smul,ih]
  | grow h1 h2 ih it=>rw [sub_mul _ _ _ _ _ _ h1 h2,act_mul,act_mul,it,ih]

theorem actualBufferedCarrierProjected432
    (R:Loom Nc)(X:GramM Nf)(R':Loom Nf)(T:StepData (More Nc) (More Nf))(q:YM.Push.SectorMeasure.Chi)(d:ℝ)
    (Q:Op SU.Slot)(hQ:star Q=Q)(hw:Odd G.count.val)(hG:G.count=L)(hP:P.roundZ≤(Nc).val)(he:0<e)
    (F:Forest (ratio G))(V:Orbit Nc)(W:Orbit Nf)
    (hx:JointB G (seine G F q d (R' W) (R V),R V) e)
    {S:Finset (Single Nc)}{b:Bool}{A:FC (Single Nc)}
    (hA:Fine (Tset Nc) S b A):
    let x:nomA M H B:=(seine G F q d (R' W) (R V),R V)
    inner ℂ (mateK Nc) (acts A (carrier P R X R' G T q d Q F V W))=
      T.density X.beta W.1 V.1 • inner ℂ (mateK Nf)
        (acts (subF G j Q X.J.M hw x A) (denZ X P R' W)):=by
  intro x
  let y:=denZ X P R' W
  let y':=acts (subF G j Q X.J.M hw x A) y
  change inner ℂ (mateK Nc) (acts A (T.density X.beta W.1 V.1 • Scree.NativeVolume432.placeOp (j:=j) G Q X.J.M x y))=_
  rw [show acts A (T.density X.beta W.1 V.1 • Scree.NativeVolume432.placeOp (j:=j) G Q X.J.M x y)=
      T.density X.beta W.1 V.1 • acts A (Scree.NativeVolume432.placeOp (j:=j) G Q X.J.M x y) from
      map_smul ((acts A).restrictScalars ℝ) _ _,inner_smul_right_eq_smul]
  rw [actualBufferedCarrierThrough432 P G x X.J.M hG hP hx he Q hQ hw hA y]
  apply congrArg (fun z:ℂ=>T.density X.beta W.1 V.1 • z)
  change inner ℂ (mateK Nc) (Scree.NativeVolume432.placeOp (j:=j) G Q X.J.M x y')=inner ℂ (mateK Nf) y'
  unfold Scree.NativeVolume432.placeOp
  rw [actualBufferedOriginalScaleRead432]
  rw [show inner ℂ (mateK Nc) _=_ from (Spire.shuttle G hG hP x hx he X.J.M).2 (cartsL (switchG G).symm y')]
  exact Fock.sigh (switchG G).symm.toEmbedding _ (shelfG ..) _ _
end
end Paper
#print axioms Paper.actualBufferedCarrierThrough432
#print axioms Paper.actualBufferedCarrierProjected432
