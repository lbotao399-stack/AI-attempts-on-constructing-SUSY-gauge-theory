import ActualOldNativeAllChannelAnchorInject432

/-! The literal four-dimensional coarse shell summability supplies
uniform weighted row and column roster masses for the actual signed
384-channel affine matrix. No period-sized proxy count. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeInverseShell851
open scoped BigOperators
noncomputable section
variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {G J:Type}[Fintype G][Fintype J]

theorem actualOldNativeWeightedAnchorSumOfInjection432
    (anchor:G→NativeSite m)(label:G→J)(hinj:Function.Injective (fun a=>(anchor a,label a)))
    (a:ℝ)(ha:0<a)(z:NativeSite m):
    ∑ x:G,Real.exp (-a*dist (anchor x) z)≤(Fintype.card J:ℝ)*nativeShellConstant a:=by
  classical
  let E:G↪(NativeSite m×J):=⟨fun x=>(anchor x,label x),hinj⟩
  let w:NativeSite m×J→ℝ:=fun p=>Real.exp (-a*dist p.1 z)
  have hs:∑ x:NativeSite m,Real.exp (-a*dist x z)≤nativeShellConstant a:=by
    have h:=actualNativeShellSum (G:=NativeSite m) (anchor:=id) (orient:=fun _=>(0,0))
      (fun x y hxy=>congrArg Prod.fst hxy) z a ha
    convert h using 1
    apply Finset.sum_congr rfl
    intro x _
    rw [dist_comm x z]
    rfl
  calc
    ∑ x:G,Real.exp (-a*dist (anchor x) z)=∑ p∈(Finset.univ:Finset G).map E,w p:=by
      rw [Finset.sum_map];rfl
    _≤∑ p:NativeSite m×J,w p:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _=>Real.exp_nonneg _)
    _=(Fintype.card J:ℝ)*∑ x:NativeSite m,Real.exp (-a*dist x z):=by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp [w,Finset.sum_const,nsmul_eq_mul]
    _≤(Fintype.card J:ℝ)*nativeShellConstant a:=mul_le_mul_of_nonneg_left hs (by positivity)

variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldOrdinaryNativeCol432 N

theorem actualOldNativeAllChannelRowAnchorShell432(hL:0<L)(hNM:N.val=L*M.val)
    (a:ℝ)(ha:0<a)(z:NativeSite M.val):
    ∑ x:Row,Real.exp (-a*dist (actualOldNativeAllChannelRowAnchor432 N M L x) z)≤
      (384*(36*(L:ℝ)^4+12))*nativeShellConstant a:=by
  have h:=actualOldNativeWeightedAnchorSumOfInjection432
    (actualOldNativeAllChannelRowAnchor432 N M L)
    (actualOldNativeAllChannelAnchorLabel432 N M L hL)
    (actualOldNativeAllChannelAnchorInject432 N M L hL hNM) a ha z
  rw [actualOldNativeAllChannelAnchorLabelCard432] at h
  exact_mod_cast h

def actualOldNativePhysicalColumnAnchor432(q:Col):NativeSite M.val:=
  nativeCenteredParent L q.1.1

abbrev ActualOldNativePhysicalColumnLabel432(L:ℕ):=Fin 4×Fin 3×(Fin 4→Fin L)
def actualOldNativePhysicalColumnLabel432(hL:0<L)(q:Col):ActualOldNativePhysicalColumnLabel432 L:=
  (q.1.2,q.2,nativeChildOffset L hL q.1.1)

theorem actualOldNativePhysicalColumnAnchorInject432(hL:0<L)(hNM:N.val=L*M.val):
    Function.Injective (fun q:Col=>(actualOldNativePhysicalColumnAnchor432 N M L q,
      actualOldNativePhysicalColumnLabel432 N L hL q)):=by
  intro q q' he
  rcases q with ⟨⟨x,i⟩,c⟩
  rcases q' with ⟨⟨y,j⟩,d⟩
  have hp:=congrArg Prod.fst he
  have hl:=congrArg Prod.snd he
  simp only [actualOldNativePhysicalColumnLabel432,Prod.mk.injEq] at hl
  obtain ⟨rfl,rfl,hd⟩:=hl
  have hx:=nativeCenteredDigitInjective L hL hNM (Prod.ext hp hd)
  change x=y at hx
  subst y
  rfl

theorem actualOldNativePhysicalColumnAnchorShell432(hL:0<L)(hNM:N.val=L*M.val)
    (a:ℝ)(ha:0<a)(z:NativeSite M.val):
    ∑ q:Col,Real.exp (-a*dist z (actualOldNativePhysicalColumnAnchor432 N M L q))≤
      12*(L:ℝ)^4*nativeShellConstant a:=by
  have hl:Fintype.card (ActualOldNativePhysicalColumnLabel432 L)=12*L^4:=by
    simp [ActualOldNativePhysicalColumnLabel432,Fintype.card_prod] <;> ring
  have h:=actualOldNativeWeightedAnchorSumOfInjection432
    (actualOldNativePhysicalColumnAnchor432 N M L)
    (actualOldNativePhysicalColumnLabel432 N L hL)
    (actualOldNativePhysicalColumnAnchorInject432 N M L hL hNM) a ha z
  rw [hl] at h
  push_cast at h
  simpa only [dist_comm z] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRowAnchorShell432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalColumnAnchorShell432
