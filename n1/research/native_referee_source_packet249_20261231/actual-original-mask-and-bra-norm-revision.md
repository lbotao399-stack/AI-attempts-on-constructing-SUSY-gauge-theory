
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

## 3. Literal source-free partial mask state from the same exceptional bank (not a new positive reference)

Original actual Startup (1) (overlap_occupied_startup_dec24) states the exact vector equality with e^R and disjoint exceptional packing over support X, nonempty assigned J⊆X, actual K(X,J) included with open tests X\J. Use true complete K_t bank after original local transfer, not a raw primitive decomposition of its signed coefficient. Each actual record i has X_i≠∅ and nonempty J_i, actual projected multiplier A_i already including own held open tests. Take the finite restriction of the complete bank to its first b occurrence IDs; at fixed held draw w these IDs may have zero A_i but are never deduplicated merely by same X,J. On the mask carrier of §1 define T_i=maskMove X_i J_i A_i. Let η be the state with the genuine repaired reference Ψ_{P_*}(w) at (∅,∅), zero at every other mask. For the actual regular plus graph plus compensating scalar multiplier e^R, use the same projected relative-excitation algebra after integration; all its letters are even, so it acts pointwise on masks. Define partial state's finite approximation
  z_b = e^R (I+T_1)…(I+T_b)η.
Expansion of the finite ordered product gives one term for each subset of actual occurrence indices, preserving the original order. The disjointness equivalence of §1 successively proves a term identically zero unless its selected X_i are pairwise disjoint. For a compatible subset its sole possible output from η is (∪X_i,∪J_i) with the product of actual A_i acting on Ψ_{P_*}. Actual projected relative-excitation operators from different compatible records are even and commute, hence any original ordering of a disjoint packing gives exactly this product; no factorial. Repeated alternative K with same support cannot both occur. This is the literal partial unmarked packing state, before testing ∪J=D(U). The accepted bra then gives exactly Startup(1), since it sums precisely over masks F=D(U). The e^R and scalar exp(−u_s) are computed from the same unmarked history, applied once; one may put exp(−u_s) in the final bra or the ket but not both. No reweighting by signed K factors.

Fixed s,d genuine absolute rooted/hit norms give Σ_i ||A_i|| ≤ C_{s,d}. Then Σ_i ||T_i||≤C_{s,d} by maskMove_norm. For all prefixes the submultiplicative operator norm bounds Π_i||I+T_i||≤exp(C_{s,d}); since η norm one, the full partial state is bounded by this times actual compensated regular multiplier norm. For two actual fitted trajectories, align their complete metadata union bank and absent entries 0, with the *same* support and predicate metadata for each aligned ID; actual changed predicate values are included in A_i−A'_i, and if metadata change use two IDs, not force equality. The exact noncommutative product telescope gives
  ||Π_{i≤b}(I+T_i)−Π_{i≤b}(I+T'_i)|| ≤ exp(Σ_{i≤b}(||T_i||+||T'_i||)) Σ_{i≤b} ||T_i−T'_i||.
No assumption of pairwise commuting the two products needed for this estimate. Actual ScheduleReflection root discrepancies at fixed level s as registered in the Packed-charge note give Σ_i ||T_i−T'_i||≤C_{s,d} U_s; support/flag masks are discrete held metadata, unchanged within the compared live records. On the same trial-independent repaired reference η, combine this with the actual compensated regular+scalar difference bound by the norm product telescope once. Uniform absolute tail of Σ||T_i|| makes z_b Cauchy at fixed s,d by the same telescope comparing a longer prefix with zeros. This proves the actual partial state estimate and cutoff-independent finite observing constant directly, not by assuming convergence of microscopic words. For varying held draws the complete bank comprises actual Borel entries and their true indicators; pointwise norm limits are Borel on the finite mask carrier, so it can supply StartPair.ket measurability under the existing same causal probability source. It does not pay the latter source or the initial R.ren equality by itself.

Small concrete native algebra leaf for the successive actual K-bank product (candidate, unreplayed): take List of actual record indices, let partialPack f xs := xs.foldr (fun i p => (1 + f i) * p) 1 in the algebra of continuous endomorphisms of the actual finite mask state; f i = maskMove X_i J_i A_i. Induct on the list, using (1+f i) P − (1+g i) Q = (1+f i)(P−Q)+(f i−g i)Q. With ||1+f i|| ≤ exp(||f i||) and nonnegative norm sums, the displayed bound follows by ring/algebraic distributivity and exp_add. All mask composition and overlap zero local lemmas in §1 are sufficient to identify each compatibility term. This is restricted to source-free K_i actual nonempty flag records; marked regular/scalar and multiple marked sources use §2's separate summed C_I and cannot be treated as optional unmarked K_i. No new generic data structure is necessary.

Exact native hook (read actual Gas.lean): `PairedWords.Packed M ε u v` existential finite type I, f/g:I→Column X, a/b real prices, x/y regular log, c/d prices, F:Finset(Finset I), l:s↦List I, common z, Perm l(s) s.toList, ||z||≤1, actual charges, exp(d+Σb)≤M, and u=unmarked x F l f z etc. Thus **partial mask state itself is a literal Packed**: X=State S E, I=actual finite K-record restriction, F=(Finset.univ : Finset I).powerset (all subsets, no final coverage!), l(s)=s.toList. Set f/g=actual maskMove columns, x/y=pointwise regular log across all masks, z=η. By exact packing definition and the compatibility identity above, unmarked x F l f z equals the partial state before D; order harmless for compatible even records, incompatible automaton gives zero. Choose a_i=||f_i||+||g_i|| and b_i=a_i+||f_i−g_i||/ε for ε>0, else a_i with equality of actual arrays at ε=0; same for regular logs. Then Charge from actual aggregate ScheduleReflection norms, exp(d+Σb)≤fixed M. Exactly `Packed.ket` and limit `Exhausted.estimate` now provide Within for the partial state, so no separate new product estimate is needed at all. This is a different admissible Packed witness from LevelData's full flag-covered physical ket: do not replace that full ket with partial state unless also composing actual final flag bra in all downstream substitutions. StartPair needs only the common unmarked partial ket norm; its marked compatibility still uses §2 columns. All source-free actual log and K array numerical bounds remain prior named source, no artificial mark or duplicated open test. No replay.

## 4. Exact finite final-coverage bra price (native sup norm, NOT ℓ¹)

Root requested norm correction explicitly. Our actual native `State S E := Mask S → E` uses ordinary finite Pi SUP norm. The earlier parenthetical ℓ¹ alternative is not the implemented norm. A single maskMove has norm ≤||A|| because each output has at most one allowed predecessor. But the final coverage functional generally has norm GREATER than one: for actual D⊆S it sums all mask states (B,D) with B⊇D. For a nonzero norm-one physical bra V and |S\D|>0, choose all such coordinates equal to one maximizing vector (or an approximate maximizer); the sum scales by the number of B. Thus no contraction claim for this final bra on sup space.

Use the actual finite subtype Covers(D)={B : Finset S | D⊆B}; define c_D(B)=((B,D),D⊆B). The map c_D is a bijection onto masks with F=D. Its count is exactly 2^{|S\D|} by B↔B\D, arbitrary subset of unassigned sites; an easier native bound is card Covers(D)≤card(Finset S)=2^{|S|} by injection B↦B.val. Therefore the actual final bra V_D(v)=Σ_{B∈Covers(D)} V(v(c_D B)) has norm ≤card Covers(D)||V||≤2^{|S|}||V||. For physical V=<Ω+,−> norm1, this is uniform at FIXED observing s,d and every D(w). The two-term StartPair.b price is 2||V_D||≤2^{|S|+1}, absorbed once in B_{d,s,list}; finite S is actual observing site roster, independent of t,N in the low comparison. All masks' contributions summed once, no cancellation or normalization by their count. This fits exact StartPair.price (not ≤1). High LevelData.bra≤1 must instead remain on the genuine complete flag-covered physical exterior ket, no final coverage sum there; the complete packing restricts F to ∪J=D before evaluation. A partial-mask Packed is only the common low ket for StartPair. This correct distinction is already explicit in §§1–3 and now proved with native sup norm.

Lean source continuation of actual Mask and State above, no replay. Can use coarser finite cardinal factor if exact `card_finset` lemma differs by version.
~~~lean
namespace ActualOriginalPair
variable {S E : Type*} [DecidableEq S] [Fintype S]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev Covers (D : Finset S) := {B : Finset S // D ⊆ B}
def coverMask (D : Finset S) (B : Covers D) : Mask S := ⟨(B.val,D),B.property⟩
theorem coverMask_flag (D : Finset S) (B : Covers D) : (coverMask D B).val.2 = D := rfl
theorem coverMask_inj (D : Finset S) : Function.Injective (coverMask D) := by
  intro B C h
  apply Subtype.ext
  exact congrArg (fun m : Mask S => m.val.1) h
theorem coverMask_complete (D : Finset S) (m : Mask S) (h : m.val.2 = D) :
    ∃! B : Covers D, coverMask D B = m := by
  have hsub : D ⊆ m.val.1 := h ▸ m.property
  let B : Covers D := ⟨m.val.1,hsub⟩
  have he : coverMask D B = m := by
    apply Subtype.ext
    exact Prod.ext rfl h.symm
  exact ⟨B,he,fun C hC => coverMask_inj D (hC.trans he.symm)⟩
noncomputable def finalCoverageBra (D : Finset S) (V : E→L[ℂ]ℂ) : State S E→L[ℂ]ℂ := by
  classical
  exact ∑ B : Covers D, V.comp (ContinuousLinearMap.proj (coverMask D B))
theorem finalCoverageBra_apply (D : Finset S) (V : E→L[ℂ]ℂ) (v : State S E) :
    finalCoverageBra D V v = ∑ B : Covers D, V (v (coverMask D B)) := by
  classical
  simp [finalCoverageBra,ContinuousLinearMap.comp_apply]
theorem finalCoverageBra_norm (D : Finset S) (V : E→L[ℂ]ℂ) :
    ‖finalCoverageBra D V‖ ≤ (Fintype.card (Covers D) : ℝ) * ‖V‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [finalCoverageBra_apply]
  calc
    ‖∑ B : Covers D, V (v (coverMask D B))‖ ≤
        ∑ B : Covers D, ‖V (v (coverMask D B))‖ := norm_sum_le _ _
    _ ≤ ∑ B : Covers D, ‖V‖ * ‖v‖ := Finset.sum_le_sum fun B _ =>
      (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (norm_nonneg _))
    _ = (Fintype.card (Covers D) : ℝ) * ‖V‖ * ‖v‖ := by simp [mul_assoc]
theorem coverCard_bound (D : Finset S) : Fintype.card (Covers D) ≤ Fintype.card (Finset S) :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective
theorem finalCoverageBra_uniform (D : Finset S) (V : E→L[ℂ]ℂ) :
    ‖finalCoverageBra D V‖ ≤ (Fintype.card (Finset S) : ℝ) * ‖V‖ :=
  (finalCoverageBra_norm D V).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast coverCard_bound D) (norm_nonneg _))
end ActualOriginalPair
~~~
Syntax caveat the dependent rewrite `h ▸ m.property` may be replaced by `by rw [←h]; exact m.property`; the mathematical proof exact. The coarser `card(Finset S)` is already sufficient and avoids any exact cardinal library lemma. No new source estimate required beyond fixed observing d,s finite. Native replay receipt pending root; no score.
