import ActualOldNativeReplicaParentGauge432
import ActualOldNativeSignedAffineCoordinateInverse432
import ActualOldNativeCurvatureAdjointCore432
/-! True signed coordinate physical stored-column intertwiner for an
arbitrary local gauge. Negative signs and inverse adjoint use the
original stored predecessor, hence the actual opposite endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
open Matrix
set_option maxHeartbeats 1500000
variable {n:ℕ}[NeZero n]
local notation "H" => ActualOldNativeAffineChannel432
local notation "R" => actualOldNativeAdjointReal432
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
def actualOldNativeSignedColumnBlock432(U:Config n)(h:H)(e:Link n):Mat:=
  if h.2 (actualOldNativeAffineSignedStoredInv432 h e).2 then 1 else -(R (U e)⁻¹)
theorem actualOldNativeSignedColumnBlockGauge432(g:Site n→SU2)(U:Config n)(h:H)(e:Link n):
    actualOldNativeSignedColumnBlock432 (actualOldLocalGaugeField432 g U) h e*R (g e.1)=
      R (g (actualOldNativeAffineSignedSite432 h (actualOldNativeAffineSignedStoredInv432 h e).1))*
        actualOldNativeSignedColumnBlock432 U h e:=by
  rcases e with ⟨x,j⟩
  by_cases he:h.2 (h.1.symm j)=true
  · simp [actualOldNativeSignedColumnBlock432,actualOldNativeAffineSignedStoredInv432,he,
      actualOldNativeAffineSignedSiteInvRight432]
  · simp [actualOldNativeSignedColumnBlock432,actualOldNativeAffineSignedStoredInv432,he,
      actualOldNativeAffineSignedSiteInvRight432,neg_mul,mul_neg]
    have hg:R ((actualOldLocalGaugeField432 g U (x,j))⁻¹)*R (g x)=
        R (g (advance x j))*R ((U (x,j))⁻¹):=by
      rw [←actualOldNativeAdjointRealMul432,←actualOldNativeAdjointRealMul432]
      congr 1
      unfold actualOldLocalGaugeField432
      dsimp only
      group
    exact hg

theorem actualOldNativeSignedColumnBlockEntry432(U:Config n)(h:H)(e:Link n)(d c:Fin 3):
    actualOldNativeSignedColumnBlock432 U h e d c=
      if h.2 (actualOldNativeAffineSignedStoredInv432 h e).2 then (if d=c then 1 else 0)
      else -adjColor (U e)⁻¹ d c:=by
  unfold actualOldNativeSignedColumnBlock432
  split <;> simp [Matrix.one_apply,actualOldNativeAdjointReal432]

theorem actualOldNativeSignedPhysicalColumnGauge432(g:Site n→SU2)(U:Config n)(h:H)
    (D' E:(Link n×Fin 3)→ℝ)
    (hD:∀e:Link n,∀c:Fin 3,
      (∑k:Fin 3,adjColor (g (actualOldNativeAffineSignedSite432 h e.1)) k c*D' (e,k))=E (e,c))
    (e:Link n)(c:Fin 3):
    (∑k:Fin 3,adjColor (g e.1) k c*
      actualOldNativeAffinePhysicalColumn432 (actualOldLocalGaugeField432 g U) h D' (e,k))=
      actualOldNativeAffinePhysicalColumn432 U h E (e,c):=by
  let o:=actualOldNativeAffineSignedStoredInv432 h e
  let B:=actualOldNativeSignedColumnBlock432 U h e
  let B':=actualOldNativeSignedColumnBlock432 (actualOldLocalGaugeField432 g U) h e
  let A:=R (g e.1)
  let A':=R (g (actualOldNativeAffineSignedSite432 h o.1))
  have hB:B'*A=A'*B:=actualOldNativeSignedColumnBlockGauge432 g U h e
  have hP:∀k:Fin 3,actualOldNativeAffinePhysicalColumn432 (actualOldLocalGaugeField432 g U) h D' (e,k)=
    ∑d:Fin 3,B' d k*D' (o,d):=by
    intro k;unfold actualOldNativeAffinePhysicalColumn432;simp only [B',o,actualOldNativeSignedColumnBlockEntry432]
  have hE:actualOldNativeAffinePhysicalColumn432 U h E (e,c)=∑d:Fin 3,B d c*E (o,d):=by
    unfold actualOldNativeAffinePhysicalColumn432;simp only [B,o,actualOldNativeSignedColumnBlockEntry432]
  rw [hE]
  simp_rw [hP]
  change (∑k:Fin 3,A k c*(∑d:Fin 3,B' d k*D' (o,d)))= _
  calc
    _=∑d:Fin 3,(B'*A) d c*D' (o,d):=by
      simp_rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro d _
      apply Finset.sum_congr rfl;intro k _;ring
    _=∑d:Fin 3,(A'*B) d c*D' (o,d):=by rw [hB]
    _=∑k:Fin 3,B k c*(∑d:Fin 3,A' d k*D' (o,d)):=by
      simp_rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro k _
      apply Finset.sum_congr rfl;intro d _;ring
    _=_:=by simp_rw [A',actualOldNativeAdjointReal432,hD]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedColumnBlockGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedPhysicalColumnGauge432
