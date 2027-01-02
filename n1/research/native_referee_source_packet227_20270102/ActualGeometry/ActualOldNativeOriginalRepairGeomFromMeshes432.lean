import ActualOldNativeOriginalRepairRankPrice432
import ActualOldNativeOriginalOwnerCandidate432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualFiniteSU2OverlapU01
 ActualNativeCurvatureChord851 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
noncomputable section

/-- Actual fixed minimum cell width and all rank fit prices selected
before the period and raw field. The hGeom output has precisely
the original scheduleFitThrough premise and no independent fit callback.
Only the true periodic cell/vertex/lift geometry and literal complete
range of the prescribed finite net remain to be registered. -/
theorem actualRepairScheduleGeometryFromMeshes432 (κ η:ℝ)(hκ:0≤κ)(hη:0<η):
    ∃R:ℕ  →  ℝ,∃Cmin:ℕ,0<Cmin∧∀ C0≥Cmin,
      (∀ k,1/(C0:ℝ)≤R k/C0)∧(∀ k,0≤R k/C0)∧
      (∀ k<5,4*(R k/C0)≤η)∧
      ∀ (n:ℕ) [NeZero n] (Cell:Type)
      (C:CellComplex (n:=n) (Cell:=Cell))(rank:Cell  →  ℕ)
      (owner:ActualFiniteSU2OverlapU01.Site n  →  Cell)
      (vert:Cell  →  Set (ActualFiniteSU2OverlapU01.Site n))(P:Cell  →  Rect)
      (G:∀ c,ActualRepairOneMesh432 C owner vert c (P c))
      (net:Cell  →  List (ActualFiniteSU2OverlapU01.Site n  →  SU2)),
      (∀ c,rank c=dim (P c)) → 
      (∀ c j,j∈active (P c) → (C0:ℤ)≤(P c).hi j-(P c).lo j) → 
      (∀ c j,j∈active (P c) → (actualBoundaryWidth432 (P c) j:ℝ)≤4*κ*C0) → 
      (∀ c x,x∈vert c → rank (owner x)≤rank c) → 
      (∀ c x,x∈vert c → owner x≠c → rank (owner x)<rank c) → 
      (∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c) → 
      (∀ (c:Cell)(g:ActualFiniteSU2OverlapU01.Site n  →  SU2),∃f∈net c,
        ∀ x∈vert c,chord (g x*(f x)⁻¹)≤1/(C0:ℝ)) → 
      ∀ (U:ActualFiniteSU2OverlapU01.Config n)(g:Frames n Cell)(c:Cell),
      ¬passes C U c (1/(C0:ℝ)) → 
      (∀ c',rank c'<rank c → passes C (repairedReference C U (1/(C0:ℝ)) g) c' (R (rank c')/C0)) → 
      ∃f∈net c,boundaryFit C (repairedReference C U (1/(C0:ℝ)) g) c f (R (rank c)/C0):=by
  classical
  obtain ⟨R,B,hB,hR,hMono,hPrice,hAdjust⟩:=actualRepairMeshPriceSequences432 κ hκ
  let S:ℝ:=∑k:Fin 5,R k.val
  have hS:∀ k:ℕ,k<5 → R k≤S:=by
    intro k hk
    exact Finset.single_le_sum (f:=fun j:Fin 5=>R j.val) (fun j _=>le_trans (by norm_num) (hR j.val)) (Finset.mem_univ ⟨k,hk⟩)
  obtain ⟨Cmin,hCmin⟩:=exists_nat_gt (max 1 (4*S/η))
  have hp:0<Cmin:=by
    have hh:1<(Cmin:ℝ):=(le_max_left _ _).trans_lt hCmin
    exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<1) hh)
  refine ⟨R,Cmin,hp,?_⟩
  intro C0 hC0
  have hC:0<C0:=hp.trans_le hC0
  have hCr:(0:ℝ)<C0:=by exact_mod_cast hC
  refine ⟨fun k=>div_le_div_of_nonneg_right (hR k) hCr.le,
    fun k=>div_nonneg (le_trans (by norm_num) (hR k)) hCr.le,?_,?_⟩
  · intro k hk
    have hsmall:4*S/η<(C0:ℝ):=(le_max_right _ _).trans_lt
      (hCmin.trans_le (by exact_mod_cast hC0))
    have hsmall':4*S<η*(C0:ℝ):=by
      have hh:4*S<(C0:ℝ)*η:=(div_lt_iff₀ hη).mp hsmall
      linarith
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hCr).mpr (by nlinarith [hS k hk])
  · intro n inst Cell C rank owner vert P G net hdim hlo hhi hVRank hVStrict hMid hNet U g c _ hPrior
    have hTop:∀ d,rank d≤4:=by
      intro d
      rw [hdim]
      exact (Finset.card_le_univ (active (P d))).trans_eq (by simp)
    apply actualRepairCandidateFromLowerRanks432 C rank owner vert net
        (fun k=>R k/C0) (fun k=>B k/C0) (1/(C0:ℝ))
        (fun k=>div_le_div_of_nonneg_right (hMono k) hCr.le) _ hVRank hVStrict hMid
        (fun d e he=>(G d).endVertex e he) hTop hNet
        (repairedReference C U (1/(C0:ℝ)) g) c hPrior
    · intro k hk d hd f H hf hh
      have hD:dim (P d)≤3:=by
        have hh:=hTop c
        have hd':rank d=dim (P d):=hdim d
        omega
      exact hAdjust k n Cell C owner vert d (P d) (G d) C0 hC hD (hlo d) (hhi d) _ f H hf hh
    · intro k
      have hh:=hPrice k
      have hp':B k/C0+2*(1/(C0:ℝ))=(B k+2)/C0:=by ring
      rw [hp']
      exact div_le_div_of_nonneg_right hh hCr.le

#print axioms actualRepairScheduleGeometryFromMeshes432
end
end XuGap.ActualRepairRectCuts432
