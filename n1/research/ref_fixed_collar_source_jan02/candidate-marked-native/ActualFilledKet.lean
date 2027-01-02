import CanonicalPairFrame
import NativeExteriorBasis
import PairedRawAlgebraBridge
import ActualForwardRaw
set_option autoImplicit false
noncomputable section
namespace Paper.ActualFilledKet
open YM.CF YM.CF.Fock YM.CF.Fock.NativeExteriorBasis YM.CF.Fock.NativeExteriorBridge
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2PairParticleHole
open XuGap.ActualU2PairedTopRecursion
open Matrix Complex Finset
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
attribute [local instance] pairSlotOrder
variable (N : ℕ+)
abbrev I (N : ℕ+) := PairSlot (pairCount N.val)

/-- Explicit increasing enumeration of the occupied prefix, in the
same flattened pair order used by the old pairWedge. -/
def prefixIndex (r : ℕ) (hr : r≤pairCount N.val) : Fin (r*2) → I N :=
  fun k=>let p:Fin r×Fin 2 := finProdFinEquiv.symm k; (Fin.castLE hr p.1,p.2)

lemma prefixIndex_mono (r : ℕ) (hr : r≤pairCount N.val) :
    StrictMono (prefixIndex N r hr) := by
  intro i j hij
  change (finProdFinEquiv (prefixIndex N r hr i)).val <
    (finProdFinEquiv (prefixIndex N r hr j)).val
  have hi : (finProdFinEquiv (prefixIndex N r hr i)).val=i.val := by
    obtain ⟨⟨a,b⟩,rfl⟩:=(finProdFinEquiv (m:=r) (n:=2)).surjective i
    simp [prefixIndex,finProdFinEquiv]
  have hj : (finProdFinEquiv (prefixIndex N r hr j)).val=j.val := by
    obtain ⟨⟨a,b⟩,rfl⟩:=(finProdFinEquiv (m:=r) (n:=2)).surjective j
    simp [prefixIndex,finProdFinEquiv]
  rw [hi,hj]
  exact hij

lemma prefixIndex_range (r : ℕ) (hr : r≤pairCount N.val) :
    Set.range (prefixIndex N r hr)=↑(Finset.univ.filter (fun i : I N=>i.1.val<r)) := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨⟨c,d⟩,rfl⟩:=(finProdFinEquiv (m:=r) (n:=2)).surjective k
    simp [prefixIndex] at hk
    simp [←hk.1,c.isLt]
  · intro h
    have ha : a.val<r := (mem_filter.mp h).2
    exact ⟨finProdFinEquiv (⟨a.val,ha⟩,b),by simp [prefixIndex]⟩

/-- Actual full unitary has the identical original occupied columns
at the prefix; no completion choice enters them. -/
lemma column_prefix (L K : List (Euc N×Euc N))
    (h : (L++K).length=pairCount N.val) (a : Fin L.length) (b : Fin 2) :
    (acts (CanonicalPairFrame.frame N (L++K) h)
      (basisKet (Fin.castLE (by rw [←h,List.length_append];omega) a,b))).ofLp =
      pairedVec N (if b=0 then (L.get a).1 else (L.get a).2) := by
  funext j
  rw [basis_act]
  unfold CanonicalPairFrame.frame CanonicalPairFrame.w CanonicalPairFrame.index
    ActualPairedCompletion.column
  simp [List.get_append_left,a.isLt]

/-- Source-level exact prefix list equality: both sorted lists are
increasing enumerations of the same index set. -/
lemma prefix_sorted (L K : List (Euc N×Euc N))
    (h : (L++K).length=pairCount N.val) :
    ((CanonicalPairFrame.prefix N L).sort (·≤·)) =
      List.ofFn (prefixIndex N L.length (by rw [←h,List.length_append];omega)) := by
  let f := prefixIndex N L.length (by rw [←h,List.length_append];omega)
  have hf := prefixIndex_mono N L.length (by rw [←h,List.length_append];omega)
  have hcard : (CanonicalPairFrame.prefix N L).card=L.length*2 := by
    rw [←Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.ofInjective f hf.injective |>.trans
      (Equiv.setCongr (prefixIndex_range N L.length _)))).symm.trans (Fintype.card_fin _)
  let F := OrderEmbedding.ofStrictMono f hf
  have hF : F=(CanonicalPairFrame.prefix N L).orderEmbOfFin hcard := by
    symm; apply Finset.orderEmbOfFin_unique'
    exact (prefixIndex_range N L.length _).symm
  apply List.ext_getElem
  · simp [hcard]
  · intro i hi hj
    change _=f ⟨i,by simpa using hj⟩
    rw [←show ∀ k : Fin (L.length*2), F k=f k from fun _=>rfl,hF]
    simp [Finset.orderEmbOfFin_apply]

/-- The raw custom pairWedge is exactly the exterior product of the
same ordered occupied native columns, two consecutive factors per
pair. This is a list-product equality only, not a phase assertion. -/
lemma pairWedge_prefix (L K : List (Euc N×Euc N))
    (h : (L++K).length=pairCount N.val) :
    pairWedge (pairedColumns N L) =
      (((CanonicalPairFrame.prefix N L).sort (·≤·)).map (fun i=>
        ExteriorAlgebra.ι ℂ (acts (CanonicalPairFrame.frame N (L++K) h) (basisKet i)).ofLp)).prod := by
  rw [prefix_sorted N L K h]
  unfold pairWedge pairedColumns
  -- The map over the flattened Fin(r*2) enumerates the two entries
  -- of List.get a consecutively, by finProdFinEquiv. Grouping the
  -- two factors uses List.prod_append/mul_assoc, with no swaps.
  simp only [List.map_map,Function.comp_def,List.map_ofFn]
  rw [List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  have hcols : (fun a : Fin L.length =>
      (List.ofFn (fun b : Fin 2 => ExteriorAlgebra.ι ℂ
        (acts (CanonicalPairFrame.frame N (L++K) h)
          (basisKet (prefixIndex N L.length (by rw [←h,List.length_append];omega)
            (finProdFinEquiv (a,b))))).ofLp)).prod) =
      (fun a : Fin L.length => ExteriorAlgebra.ι ℂ (pairedVec N (L.get a).1) *
        ExteriorAlgebra.ι ℂ (pairedVec N (L.get a).2)) := by
    funext a
    simp [List.ofFn_succ,prefixIndex,column_prefix N L K h]
  simp only [finProdFinEquiv_apply] at hcols
  rw [hcols]
  rw [List.ofFn_getElem_eq_map]
  rfl

/-- Exact actual occupied vector identity, modulo native replay of
prefix_sorted/pairWedge_prefix and the earlier frame lemmas. -/
theorem actual_filled_eq (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U≠0)
    (L : List (Euc N×Euc N)) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L) :
    filled (OldPairedPort.pairMatrixNative N (occupiedLinked N U))
      (PairedRawAlgebraBridge.donor N) = exteriorToWave (pairWedge (pairedColumns N L)) := by
  obtain ⟨K,hK,hH⟩:=ActualPairedCompletion.complete_actual N β hc U hw L hL
  have h := ActualPairedCompletion.full_count N (L++K) hH
  let V := CanonicalPairFrame.frameU N (L++K) h hH
  have hreg := (Paper.wilsonFamily N β hc).regular U hw
  rw [CanonicalPairFrame.frame_projection N U hreg L K hL hK h hH]
  let W := CanonicalPairFrame.prefixList N L.length (by rw [←h,List.length_append];omega)
  have hW : slots W=CanonicalPairFrame.prefix N L := CanonicalPairFrame.prefixList_slots N _ _
  rw [←hW]
  rw [filled_paired_wedge V _ W (PairedRawAlgebraBridge.donor_skew N)]
  · rw [hW,pairWedge_prefix N L K h,wave_columns]
    rfl
  · change OrderedPairs (congrC (star V) (OldPairedPort.pairMatrixNative N (J N))) W
    rw [CanonicalPairFrame.donor_exact N (L++K) h hH]
    exact CanonicalPairFrame.ordered_prefix N _ _

end Paper.ActualFilledKet
