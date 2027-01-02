import OriginalActualNativeGroupedPathPrice851

/-! Actual compiled native rootedBond linearity and finite absolute
row bound on its OWN pair/connector read arguments. No global fine
cochain supremum, and no numerical row fitted from the desired gap.
Used for physical local gradient insertion into Q1. -/
noncomputable section
namespace XuGap.ActualNativeSignedRootedPredictor851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeGroupedPathPrice851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualSumSigned_sub432 (A B:Cochain n)(x:Site n)(p:List Step):
    sumSigned (A-B) x p=sumSigned A x p-sumSigned B x p:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>
    cases s <;> simp [sumSigned,stepVal,Pi.sub_apply,ih] <;> ring

/-- Literal stored argument cap on the true actual read list. -/
theorem actualSumSigned_readBound432 (A:Cochain n)(x:Site n)(p:List Step)
    (D:ℝ)(hD:0≤D)(h:∀e∈actualRouteReads x p,|A e|≤D):
    |sumSigned A x p|≤(p.length:ℝ)*D:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>
    have hh:|stepVal A x s|≤D:=by
      have he:=h (stepStoredLink x s) (by simp [actualRouteReads])
      cases s <;> simpa [stepVal,stepStoredLink] using he
    have ht:∀e∈actualRouteReads (stepEnd x s) p,|A e|≤D:=by
      intro e he
      exact h e (by simp only [actualRouteReads,List.mem_cons];exact Or.inr he)
    calc
      _≤|stepVal A x s|+|sumSigned A (stepEnd x s) p|:=by
        rw [sumSigned]; exact abs_add_le _ _
      _≤D+(p.length:ℝ)*D:=add_le_add hh (ih (stepEnd x s) ht)
      _=_:=by simp [Nat.cast_succ] <;> ring

variable {S T J K P:Type}[Fintype S][Nonempty S][Fintype T][Nonempty T]
  [Fintype J][Fintype K][Fintype P]

theorem actualFrameResponse_sub432
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)(A B:Cochain n)(x:S):
    frameResponse site path w (A-B) x=
      frameResponse site path w A x-frameResponse site path w B x:=by
  unfold frameResponse
  simp_rw [actualSumSigned_sub432,mul_sub,Finset.sum_sub_distrib]
  ring

/-- True full finite pair/order sum, original weights normalized once.
Length bound is on the actual literal pair paths in this patch. -/
theorem actualFrameResponseReadBound432
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)
    (hw:∀o,0≤w o)(hwn:∑o,w o=1)(A:Cochain n)(x:S)
    (Klen:ℕ)(D:ℝ)(hD:0≤D)(hlen:∀y o,(path x y o).length≤Klen)
    (hread:∀y o,∀e∈actualRouteReads (site x) (path x y o),|A e|≤D):
    |frameResponse site path w A x|≤(Klen:ℝ)*D:=by
  have hpos:0<(Fintype.card S:ℝ):=by exact_mod_cast Fintype.card_pos
  have hb:∀y o,|sumSigned A (site x) (path x y o)|≤(Klen:ℝ)*D:=by
    intro y o
    have he:=actualSumSigned_readBound432 A (site x) (path x y o) D hD (hread y o)
    exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen y o) hD)
  unfold frameResponse
  rw [abs_div,abs_neg,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).2
  calc
    _≤∑y:S,|∑o:J,w o*sumSigned A (site x) (path x y o)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑y:S,∑o:J,|w o*sumSigned A (site x) (path x y o)|:=
      Finset.sum_le_sum (fun y _=>Finset.abs_sum_le_sum_abs _ _)
    _≤∑y:S,∑o:J,w o*((Klen:ℝ)*D):=by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro o _
      rw [abs_mul,abs_of_nonneg (hw o)]
      exact mul_le_mul_of_nonneg_left (hb y o) (hw o)
    _=_:=by
      have he:(∑o:J,w o*((Klen:ℝ)*D))=(Klen:ℝ)*D:=by
        rw [←Finset.sum_mul,hwn,one_mul]
      simp_rw [he]
      simp [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

/-- Exact original normalized rooted predictor is real-linear in
its native input cochain, even with repeats in the ordered samples. -/
theorem actualRootedBond_sub432
    (site:S→Site n)(site':T→Site n)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(root:S)(root':T)(left:P→S)(right:P→T)
    (conn:P→List Step)(weight:P→ℝ)(A B:Cochain n):
    rootedBond site site' path path' w w' root root' left right conn weight (A-B)=
      rootedBond site site' path path' w w' root root' left right conn weight A-
        rootedBond site site' path path' w w' root root' left right conn weight B:=by
  unfold rootedBond
  simp_rw [actualFrameResponse_sub432,actualSumSigned_sub432]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Reference rooted predictor size from actual pair and connector
read caps. Two frame differences yield 2K_left+2K_right, and the
literal straight connector length is paid once. No number of box
choices because true weights normalize once. -/
theorem actualRootedBondReadBound432
    (site:S→Site n)(site':T→Site n)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(hw:∀o,0≤w o)(hw':∀o,0≤w' o)
    (hwn:∑o,w o=1)(hwn':∑o,w' o=1)
    (root:S)(root':T)(left:P→S)(right:P→T)(conn:P→List Step)(weight:P→ℝ)
    (hweight:∀i,0≤weight i)(hweightN:∑i,weight i=1)(A:Cochain n)
    (KL KR KC:ℕ)(D:ℝ)(hD:0≤D)
    (hlenL:∀x y o,(path x y o).length≤KL)(hlenR:∀x y o,(path' x y o).length≤KR)
    (hlenC:∀i,(conn i).length≤KC)
    (hreadL:∀x y o,∀e∈actualRouteReads (site x) (path x y o),|A e|≤D)
    (hreadR:∀x y o,∀e∈actualRouteReads (site' x) (path' x y o),|A e|≤D)
    (hreadC:∀i,∀e∈actualRouteReads (site (left i)) (conn i),|A e|≤D):
    |rootedBond site site' path path' w w' root root' left right conn weight A|≤
      (2*(KL:ℝ)+2*(KR:ℝ)+KC)*D:=by
  have hL:∀x:S,|frameResponse site path w A x|≤(KL:ℝ)*D:=
    fun x=>actualFrameResponseReadBound432 site path w hw hwn A x KL D hD (hlenL x) (hreadL x)
  have hR:∀x:T,|frameResponse site' path' w' A x|≤(KR:ℝ)*D:=
    fun x=>actualFrameResponseReadBound432 site' path' w' hw' hwn' A x KR D hD (hlenR x) (hreadR x)
  have hC:∀i:P,|sumSigned A (site (left i)) (conn i)|≤(KC:ℝ)*D:=by
    intro i
    exact (actualSumSigned_readBound432 A (site (left i)) (conn i) D hD (hreadC i)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlenC i) hD)
  unfold rootedBond
  calc
    _≤∑i:P,|weight i*((frameResponse site path w A (left i)-frameResponse site path w A root)+
       sumSigned A (site (left i)) (conn i)-
       (frameResponse site' path' w' A (right i)-frameResponse site' path' w' A root'))|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑i:P,weight i*((2*(KL:ℝ)+2*(KR:ℝ)+KC)*D):=by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hweight i)]
      apply mul_le_mul_of_nonneg_left _ (hweight i)
      have ha:=abs_sub (frameResponse site path w A (left i)) (frameResponse site path w A root)
      have hb:=abs_sub (frameResponse site' path' w' A (right i)) (frameResponse site' path' w' A root')
      have hc:=abs_add_le (frameResponse site path w A (left i)-frameResponse site path w A root)
        (sumSigned A (site (left i)) (conn i))
      have hd:=abs_sub ((frameResponse site path w A (left i)-frameResponse site path w A root)+
          sumSigned A (site (left i)) (conn i))
        (frameResponse site' path' w' A (right i)-frameResponse site' path' w' A root')
      linarith [hL (left i),hL root,hR (right i),hR root',hC i]
    _=_:=by rw [←Finset.sum_mul,hweightN,one_mul]

end XuGap.ActualNativeSignedRootedPredictor851
#print axioms XuGap.ActualNativeSignedRootedPredictor851.actualSumSigned_readBound432
#print axioms XuGap.ActualNativeSignedRootedPredictor851.actualRootedBond_sub432
#print axioms XuGap.ActualNativeSignedRootedPredictor851.actualRootedBondReadBound432
