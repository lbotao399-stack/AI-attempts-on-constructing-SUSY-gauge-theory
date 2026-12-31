import FreeGaussianSmooth
import RadialFilteredInvariant

/-! Choose representatives in the actual nonconstant invariant label
preimage, rather than an arbitrary section of the whole Classical space.
This removes a redundant scalar-centering proof and makes the actual
free one-point function zero directly. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry
open LinearJets.RadialRaw
namespace LinearJets.RadialGaussian

def rawLabels : Submodule ℂ Raw := ⨆ n, polyDim n

theorem rawLabels_map : rawLabels.map classicalZero.mkQ = labels := by
  simp [rawLabels,labels,labelsUpTo,Submodule.map_iSup]

def toLabel : rawLabels →ₗ[ℂ] Label :=
  (classicalZero.mkQ.comp rawLabels.subtype).codRestrict labels fun P => by
    rw [←rawLabels_map]
    exact ⟨P.1,P.2,rfl⟩

theorem toLabel_surj : Function.Surjective toLabel := by
  intro V
  have h := V.2
  rw [←rawLabels_map] at h
  obtain ⟨P,hP,e⟩ := h
  exact ⟨⟨P,hP⟩,Subtype.ext e⟩

def preimageSection : Label→ₗ[ℂ] rawLabels :=
  Classical.choose (toLabel.exists_rightInverse_of_surjective toLabel_surj)

theorem preimageSection_right : toLabel.comp preimageSection=LinearMap.id :=
  Classical.choose_spec (toLabel.exists_rightInverse_of_surjective toLabel_surj)

def rawRepresentative : Label→ₗ[ℂ] Raw := rawLabels.subtype.comp preimageSection

theorem rawRepresentative_mk (V : Label) : classicalZero.mkQ (rawRepresentative V)=V.1 := by
  have q := DFunLike.congr_fun preimageSection_right V
  exact congrArg Subtype.val q

theorem rawLabels_no_constant (P : Raw) (h : P∈rawLabels) : coeff [] P=0 := by
  have e : rawLabels ≤ LinearMap.ker (coeffL []) := by
    apply iSup_le
    intro n P h
    change P∈rawDim n ∧ _ at h
    have hP := h.1
    unfold rawDim at hP
    induction hP using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
    | mem x hx =>
      obtain ⟨l,hn,hw,rfl⟩ := hx
      change coeff [] (word l)=0
      rw [coeff_word,if_neg hn]
  exact e h

theorem rawLabels_expand (P : Raw) (h : P∈rawLabels) : expandL P∈rawLabels := by
  have e : rawLabels ≤ rawLabels.comap expandL := by
    apply iSup_le
    intro n P hP
    exact Submodule.mem_iSup_of_mem n (expand_poly hP)
  exact e h

/-- Actual finite Wick map using a nonconstant raw section. Once slot
kernel descent is proved it equals G from any other classical section. -/
def GLabels : Points := fun k x => (pointRawML x).compLinearMap (fun _ => rawRepresentative)

def SLabels : Schwinger := by
  classical
  exact fun k V f => if k=0 then 1 else if TimeOrdered f then
    ∫ x : Fin k → E4, GLabels k x V * ∏ j, f j (x j) else 0

theorem representative_expanded_no_constant (V : Label) :
    coeff [] (expand (rawRepresentative V))=0 := by
  apply rawLabels_no_constant
  exact rawLabels_expand _ (preimageSection V).2

theorem wickRec_single_nonempty (x : Fin 1→R4) (n : ℕ) {l : List (Tagged 1)} (h : l≠[]) : wickRec x n l=0 := by
  cases n with
  | zero => cases l <;> simp_all [wickRec]
  | succ n =>
    cases l with
    | nil => contradiction
    | cons a l =>
      simp only [wickRec]
      apply Finset.sum_eq_zero
      intro i hi
      have e : a.slot=(l.get i).slot := Subsingleton.elim _ _
      simp [e]

theorem wick_single (x : Fin 1→R4) (w : Fin 1→FreeMonoid Factor) :
    wickWord x w = if (w 0).toList=[] then 1 else 0 := by
  unfold wickWord
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
  split_ifs with h
  · simp [h,wickRec]
  · apply wickRec_single_nonempty
    simpa using h

/-- Exact reference centering: no same-slot Wick contraction and no
constant term in the actual chosen expanded label. -/
theorem centered_labels (V : Label) (x : Fin 1→E4) : GLabels 1 x (fun _ => V)=0 := by
  classical
  change dfinsuppMoment (fun i => oldCoords (x i))
    (fun _ => coefficients (expand (rawRepresentative V)))=0
  simp only [dfinsuppMoment,MultilinearMap.fromDFinsuppEquiv_apply,MultilinearMap.mkPiRing_apply,wick_single]
  apply Finset.sum_eq_zero
  intro w hw
  split_ifs with h
  · have q : w 0=FreeMonoid.ofList [] := by simpa [h] using (FreeMonoid.ofList_toList (w 0)).symm
    have z : coefficients (expand (rawRepresentative V)) (w 0)=0 := by
      rw [q]; exact representative_expanded_no_constant V
    rw [Fin.prod_univ_one,z,mul_zero]
  · simp

#print axioms LinearJets.RadialGaussian.toLabel_surj
#print axioms LinearJets.RadialGaussian.rawRepresentative_mk
#print axioms LinearJets.RadialGaussian.representative_expanded_no_constant
#print axioms LinearJets.RadialGaussian.centered_labels
end LinearJets.RadialGaussian
