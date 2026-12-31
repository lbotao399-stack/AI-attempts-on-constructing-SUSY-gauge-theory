
# Exact original two-current mask operator and StartPair finite registration
Companion PR2368-actual-original-two-current-pair-start-history-mask-and-charge-source-dec31 §§1–5 and PR2368-actual-original-paired-history-prefix-feedback-source-dec31. All three peers NARROW ACCEPT concrete physical source. B1 lowest odd R equality as fixed actual reference: R.ren gamma0=a_N^{7/2}(t_Nh_N)^{-1} M_{N−1}^{−1}…M_r^{-1}v_r in true clover×one spinor basis, v_r=a_r^{-7/2}t_rh_r e; other gamma and scalar shift 0. Native actual fitted M and R identity supplier remains B1/U10 lane; no refit. Same original single-grid AP. 

## 1. Exact mask transition
For actual original selected record (X,J⊆X), compatibility B∩X=∅, append m=(B,F) to (B∪X,F∪J). Regular/scalar X=J=∅. Given A actual projected relative-excitation operator, define (M_X(A)v)(q)=A(v(m)) if unique compatible m such that append m=q, zero otherwise. Existence finite, uniqueness from prior addMask_inj. Disjoint records X,Y compose iff original m disjoint X∪Y and X∩Y=∅, resulting union masks exact; otherwise product zero. Thus M_X(A)M_Y(B)=M_{X∪Y,J∪K}(AB) when disjoint, zero otherwise. Exact ordered source sign (odd anticommutation in actual relative-excitation space not raw CAR), true open tests X\\J and actual flags kept inside each record. Final bra accepts D(U). Sup product norm gives ||M_X(A)||≤||A|| (one/zero predecessor per q), linearity in A implies same difference bound with identical physical masks on both starts (union bank, zero if absent). Sum actual marked records then Within.sum gives total C_I value and discrepancy ≤actual summed individual op-norm prices; no extra mask count in columns, final bra norm≤#masks fixed s,d. This precisely registers actual Products(6),(9),(10) prices, not scalar posthoc inference. Countable paths first summed by true complete physical metadata under actual absolute bounds. Unmarked high Packed separate as prior.

Native small source candidate below continues prior addMask_inj definitions (Mathlib-only). PiProd .ilean confirms CLM.pi/proj/pi_apply/proj_apply; norm .ilean names pi_norm_le_iff_of_nonneg and norm_le_pi_norm. Lightweight #check stdin timeout25s empty log exit124; no heavy retry or pass claimed.

```lean
namespace ActualOriginalPair
variable {S E : Type*} [DecidableEq S] [Fintype S]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem addMask_allowed (m : Mask S) (X Y K : Finset S) (hK : K ⊆ Y) :
    Disjoint m.val.1 Y ∧ Disjoint (addMask Y K hK m).val.1 X ↔
    Disjoint m.val.1 (Y ∪ X) ∧ Disjoint Y X := by
  change Disjoint m.val.1 Y ∧ Disjoint (m.val.1 ∪ Y) X ↔ _
  simp only [Finset.disjoint_union_left,Finset.disjoint_union_right]
  tauto
theorem addMask_merge (m : Mask S) (X J Y K : Finset S)
    (hJ : J ⊆ X) (hK : K ⊆ Y) :
    addMask X J hJ (addMask Y K hK m) =
      addMask (Y∪X) (K∪J) (Finset.union_subset_union hK hJ) m := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [addMask,Finset.union_assoc]
abbrev State (S : Type*) [DecidableEq S] (E : Type*) := Mask S → E
def HasPred (X J : Finset S) (hJ : J ⊆ X) (q : Mask S) : Prop :=
  ∃ m : Mask S, Disjoint m.val.1 X ∧ addMask X J hJ m = q
def maskMove (X J : Finset S) (hJ : J ⊆ X) (A : E→L[ℂ]E) :
    State S E →L[ℂ] State S E := by
  classical
  exact ContinuousLinearMap.pi (fun q =>
    if h : HasPred X J hJ q then
      A.comp (ContinuousLinearMap.proj (Classical.choose h))
    else 0)
theorem maskMove_apply_has (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) (v : State S E) (q : Mask S)
    (h : HasPred X J hJ q) :
    maskMove X J hJ A v q = A (v (Classical.choose h)) := by
  classical
  simp [maskMove,h,ContinuousLinearMap.comp_apply]
theorem maskMove_apply_none (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) (v : State S E) (q : Mask S)
    (h : ¬ HasPred X J hJ q) :
    maskMove X J hJ A v q = 0 := by
  classical
  simp [maskMove,h]
theorem maskMove_apply_add (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) (v : State S E) (m : Mask S) (hm : Disjoint m.val.1 X) :
    maskMove X J hJ A v (addMask X J hJ m) = A (v m) := by
  classical
  have h : HasPred X J hJ (addMask X J hJ m) := ⟨m,hm,rfl⟩
  rw [maskMove_apply_has X J hJ A v _ h]
  have he := Classical.choose_spec h
  rw [addMask_inj hJ he.1 hm he.2]
theorem maskMove_sub (X J : Finset S) (hJ : J ⊆ X) (A B : E→L[ℂ]E) :
    maskMove X J hJ A - maskMove X J hJ B = maskMove X J hJ (A-B) := by
  classical
  ext v q
  by_cases h : HasPred X J hJ q
  · simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply,
      maskMove_apply_has X J hJ _ _ _ h]
  · simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply,
      maskMove_apply_none X J hJ _ _ _ h,sub_zero]
theorem maskMove_norm (X J : Finset S) (hJ : J ⊆ X)
    (A : E→L[ℂ]E) : ‖maskMove X J hJ A‖ ≤ ‖A‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg v))).2
  intro q
  by_cases h : HasPred X J hJ q
  · rw [maskMove_apply_has X J hJ A v q h]
    exact (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (norm_nonneg _))
  · rw [maskMove_apply_none X J hJ A v q h,norm_zero]
    positivity
end ActualOriginalPair
```
Native exact old bank Within sum: for each actual complete record i with support/flag X_i,J_i and same physical/retained f_i,g_i, actual value B_i and discrepancy D_i (actual Products norm plus scalar), maskMove_norm gives each same cap, maskMove_sub gives difference cap. PairedWords.Within.sum over true finite/truncated chronological bank; absolute closure to completed finite C_I. This applies same actual field orders and original stable metadata, not generic independently chosen coefficients. Tactic syntax unreplayed including finite Pi norm argument.

## 2. Same full I-indexed Gram operator key (not separate pair histories)
Earlier S=Fin3 exact only one diagonal pair k=1. For actual midpoint two times r,s use common I=Fin2, S=I×I×Fin3, first/next shared all xy. Lists xy0=[(x,y,2)] true connected, xy1=[(x,y,0),(x,y,1)] two singleton order; bra +V,−V. Same actual mask carrier, common unmarked partial ket, same D(U) read, same original physical and retained law for every xy. Four pair-specific coefficients computed on same one actual fit, B finite max over x,y. Reflected-negative vs positive profiles disjoint for all even diagonal. Concrete exact signed read/degree/price native candidate:
```lean
import PairedWords.StartPair
noncomputable section
namespace PairedWords
open MeasureTheory Filter
open scoped BigOperators
variable {I X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [MeasurableSpace Ω]
abbrev ActualPairKey (I : Type) := I × I × Fin 3
def actualPairLists (x y : I) : Fin 2 → List (ActualPairKey I) :=
  fun j => if j.val=0 then [(x,y,2)] else [(x,y,0),(x,y,1)]
def actualPairBras (V : X→L[ℂ]ℂ) : Fin 2 → X→L[ℂ]ℂ :=
  fun j => if j.val=0 then V else -V
theorem actualPairRead
    (A : ActualPairKey I→Column X) (V : X→L[ℂ]ℂ) (v : X) (x y : I) :
    coefficient (actualPairLists x y) (actualPairBras V) A v =
      V (A (x,y,2) v) - V (A (x,y,0) (A (x,y,1) v)) := by
  simp [coefficient,Fin.sum_univ_two,actualPairLists,actualPairBras,
    termValue,opWord,sub_eq_add_neg]
theorem actualPairDegree (x y : I) (j : Fin 2) : ((actualPairLists x y) j).length ≤ 2 := by
  fin_cases j <;> simp [actualPairLists]
theorem actualPairBraPrice (V : X→L[ℂ]ℂ) :
    ∑ j, ‖actualPairBras V j‖ = 2 * ‖V‖ := by
  simp [Fin.sum_univ_two,actualPairBras,two_mul]
end PairedWords
end
```
Actual StartPair witness fields explicitly: ν,p from common actual reference and normalized conditional draws; law=actual Density, ket common partial unmarked state normalized by actual exp(−u_s)ZA; l=actualPairLists; b x y w=actualPairBras(V(w)); first/next w (x,y,i)=completed true physical/retained summed mask columns C_i. terms=actualPairDegree; price from actualPairBraPrice ≤B fixed; size common partial ket ≤B; arrays Within B (B ω_s) from actual Products(6),(9),(10) and maskMove bounds. first/next_meas finite actual Borel operator rows and same reference, exact read via actualPairRead. microscopic and retained exact actual source coefficient before final coverage with one physical Z (not new scalar binding); use actualPairRead to identify both. Thus one exact StartPair for all xy (same physical lower/upper observed histories), not separately selected positive matrices. High LevelData t true original complete unmarked Packed (own comp scalar once), same physical retained operator, actual Plan via whole conditional pullback. Earliest numerical typed R.ren and complete chronological generated coefficient source remain; native finite source leaves not passed.
