import ActualOldNativeRatioPhysicalVertexCoverBudget432
/-! Original full-read physical support cover: union of true local
formula neighborhoods P over each original ordered read. Explicit
per-vertex cover count and inverse-root count; exact root budget,
no evaluated-nonzero locality, no per-volume factor. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851 XuGap.ActualRatioHalfWeightChain851
open scoped Matrix BigOperators
noncomputable section
variable {G I X:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I][Fintype X][DecidableEq X]
variable [DecidableEq (RatioLabel G I)]
theorem actualOldNativeRatioSupportUnionCard432(loc:I↪G)(P:G→Finset X)(C0:ℕ)(hP:∀p,(P p).card≤C0)(l:RatioLabel G I):
    (actualOldNativeRatioSupportUnion432 loc P l).card≤C0*(ratioFullReads loc l).length:=by
  unfold actualOldNativeRatioSupportUnion432
  calc
    _≤∑p∈(ratioFullReads loc l).toFinset,(P p).card:=Finset.card_biUnion_le
    _≤∑p∈(ratioFullReads loc l).toFinset,C0:=Finset.sum_le_sum (fun p _=>hP p)
    _≤C0*(ratioFullReads loc l).length:=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [mul_comm]
      have hc(p:List G):p.toFinset.card≤p.length:=by
        induction p with
        | nil=>simp
        | cons x p ih=>rw [List.toFinset_cons,List.length_cons]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
      exact Nat.mul_le_mul_left _ (hc _)

theorem actualOldNativeRatioPhysicalSupportCoverPrice432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(y C:ℝ)(hy:0<y)(hC:0≤C)(hβ:‖β‖≤C*y)
    (loc:I↪G)(dist:G→G→ℝ)(η δ a α:ℝ)(hη:0≤η)(hδ:0≤δ)(ha:0≤a)(hα:0≤α)(hd:∀i j,0≤dist i j)
    (hEr:rowCap (halfWeight dist η (A*actualSymCovariance A O-1)) δ)
    (hEc:colCap (halfWeight dist η (A*actualSymCovariance A O-1)) δ)
    (hAr:rowCap (halfWeight dist η A) a)(hAc:colCap (halfWeight dist η A) a)
    (F:Finset (RatioLabel G I))(P:G→Finset X)(C0 N0:ℕ)(hP:∀p,(P p).card≤C0)
    (hδsmall:δ*Real.exp (α*C0)≤1/4)
    (root:X)(hRoot:(Finset.univ.filter (fun p:G=>root∈P p)).card≤N0)
    (ℓ:ℝ)(hℓ:0≤ℓ)(hL:∀i:I,ratioPrice A O j β (Real.sqrt y)⁻¹ loc (.linear i)≤ℓ):
    let b:=ratioPrice A O j β (Real.sqrt y)⁻¹ loc
    (∑l∈F.filter (fun l=>root∈actualOldNativeRatioSupportUnion432 loc P l),
      b l*Real.exp (α*(actualOldNativeRatioSupportUnion432 loc P l).card))≤
      (N0:ℝ)*(ℓ*Real.exp (α*C0)+6*δ*Real.sqrt (C/2)*a*Real.exp (3*α*C0)):=by
  intro b
  let B:=fun l:RatioLabel G I=>b l*Real.exp (α*(actualOldNativeRatioSupportUnion432 loc P l).card)
  let T:=ℓ*Real.exp (α*C0)+6*δ*Real.sqrt (C/2)*a*Real.exp (3*α*C0)
  have hT:0≤T:=by unfold T;positivity
  have hb(l:RatioLabel G I):0≤b l:=Real.sqrt_nonneg _
  have hB(l:RatioLabel G I):0≤B l:=mul_nonneg (hb l) (Real.exp_nonneg _)
  have hroot:=actualOldNativeRatioSupportRootSum432 loc P F B (fun l _=>hB l) root
  refine hroot.trans ?_
  calc
    _≤∑p∈Finset.univ.filter (fun p:G=>root∈P p),T:=by
      apply Finset.sum_le_sum
      intro p hp
      have h:=actualOldNativeRatioPhysicalVertexCoverBudget432 A O j β y C hy hC hβ loc dist η δ a hη hδ α (C0:ℝ) hα (by positivity) hδsmall ha hd hEr hEc hAr hAc F p ℓ hℓ hL
      refine (Finset.sum_le_sum (fun l hl=>?_)).trans h
      have hc:((actualOldNativeRatioSupportUnion432 loc P l).card:ℝ)≤(C0:ℝ)*(ratioFullReads loc l).length:=by
        exact_mod_cast actualOldNativeRatioSupportUnionCard432 loc P C0 hP l
      unfold B
      calc
        _=b l*((ratioFullReads loc l).count p:ℝ)*Real.exp (α*(actualOldNativeRatioSupportUnion432 loc P l).card):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hc hα])) (mul_nonneg (hb l) (Nat.cast_nonneg _))
    _≤(N0:ℝ)*T:=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRoot) hT
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioSupportUnionCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPhysicalSupportCoverPrice432
