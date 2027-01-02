import Step05ActualOriginalPeriodicColorCenters432
import Step05ActualOriginalPeriodicRectCoherence432
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Original finite center radius rule, all failed endpoint tests,
not a free choice of compatible boxes. The original packing bound
is proved in the companion mathematical note. Native bounded
neighbor packing will be a separate leaf. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

def actualNearOffset432 (x y:Site n):Index:=Classical.choose (nativeSupSpec x y)

theorem actualNearOffsetSpec432 (x y:Site n):
    torusShift x (actualNearOffset432 x y)=y ∧
      ∀j,|actualNearOffset432 x y j|≤(nativeSupDist x y:ℤ):=
  Classical.choose_spec (nativeSupSpec x y)

def actualCandidateRadius432 (H C0 m:ℕ):ℕ:=H+2*C0*(m+1)

def actualEndpointSign432 (b:Bool):ℤ:=if b then 1 else -1

abbrev OriginalEndpointTest432 (n:ℕ):Type:=Site n×Fin 4×Bool×Bool

def actualRadiusEarlier432 (r:ℕ)(centers:Finset (Site n))
    (cc:Site n → ℕ)(x:Site n):Finset (Site n):=
  centers.filter (fun y=>cc y<cc x∧nativeSupDist x y≤r)

def actualRadiusTestRoster432 (r:ℕ)(centers:Finset (Site n))
    (cc:Site n → ℕ)(x:Site n):Finset (OriginalEndpointTest432 n):=
  (actualRadiusEarlier432 r centers cc x).product Finset.univ

def actualBadEndpoint432 (H C0:ℕ)(Rold:Site n → ℕ)(x:Site n)
    (q:OriginalEndpointTest432 n)(m:ℕ):Prop:=
  |actualEndpointSign432 q.2.2.1*(actualCandidateRadius432 H C0 m:ℤ)-
    (actualNearOffset432 x q.1 q.2.1+actualEndpointSign432 q.2.2.2*(Rold q.1:ℤ))|<(C0:ℤ)

def actualRadiusAllowed432 (r H C0:ℕ)(centers:Finset (Site n))
    (cc:Site n → ℕ)(Rold:Site n → ℕ)(x:Site n)(m:ℕ):Prop:=
  ∀q∈actualRadiusTestRoster432 r centers cc x,¬actualBadEndpoint432 H C0 Rold x q m

/-- One earlier endpoint/sign/direction can forbid at most one
candidate: distinct candidate radii differ by >=2 C0. -/
theorem actualSingleEndpointAtMostOne432 (H C0:ℕ)(hC:0<C0)
    (Rold:Site n → ℕ)(x:Site n)(q:OriginalEndpointTest432 n)(m m':ℕ)
    (h:actualBadEndpoint432 H C0 Rold x q m)
    (h':actualBadEndpoint432 H C0 Rold x q m'):m=m':=by
  have hc:(0:ℤ)<C0:=by exact_mod_cast hC
  unfold actualBadEndpoint432 at h h'
  have hl:=abs_lt.mp h
  have hl':=abs_lt.mp h'
  generalize he:actualEndpointSign432 q.2.2.1=e at hl hl'
  have hSign:e=1∨e=-1:=by
    rw [←he]
    cases q.2.2.1 <;> simp [actualEndpointSign432]
  simp only [actualCandidateRadius432,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hl hl'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hm|hm
  · have hlt:(m:ℤ)+1≤(m':ℤ):=by exact_mod_cast Nat.succ_le_of_lt hm
    have hh:(C0:ℤ)*((m:ℤ)+1)≤(C0:ℤ)*(m':ℤ):=mul_le_mul_of_nonneg_left hlt hc.le
    rcases hSign with rfl|rfl <;> nlinarith
  · have hlt:(m':ℤ)+1≤(m:ℤ):=by exact_mod_cast Nat.succ_le_of_lt hm
    have hh:(C0:ℤ)*((m':ℤ)+1)≤(C0:ℤ)*(m:ℤ):=mul_le_mul_of_nonneg_left hlt hc.le
    rcases hSign with rfl|rfl <;> nlinarith

def actualRadiusForbidden432 (H C0 M:ℕ)(Rold:Site n → ℕ)(x:Site n)
    (q:OriginalEndpointTest432 n):Finset ℕ:=by
  classical
  exact (Finset.range (M+1)).filter (actualBadEndpoint432 H C0 Rold x q)

theorem actualRadiusOneForbidden432 (H C0 M:ℕ)(hC:0<C0)
    (Rold:Site n → ℕ)(x:Site n)(q:OriginalEndpointTest432 n):
    (actualRadiusForbidden432 H C0 M Rold x q).card≤1:=by
  classical
  apply Finset.card_le_one.mpr
  intro m hm m' hm'
  exact actualSingleEndpointAtMostOne432 H C0 hC Rold x q m m'
    (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hm').2

/-- Actual finite test roster has 16 tests per earlier center
(four coordinates and two endpoint signs on each side). -/
theorem actualRadiusRosterCard432 (r:ℕ)(centers:Finset (Site n))
    (cc:Site n → ℕ)(x:Site n):
    (actualRadiusTestRoster432 r centers cc x).card=
      16*(actualRadiusEarlier432 r centers cc x).card:=by
  simp [actualRadiusTestRoster432,Finset.card_product,Fintype.card_prod]
  ring

theorem actualRadiusCandidateExists432 (r H C0 B:ℕ)(hC:0<C0)
    (centers:Finset (Site n))(cc:Site n → ℕ)(Rold:Site n → ℕ)(x:Site n)
    (hCount:(actualRadiusEarlier432 r centers cc x).card≤B):
    ∃m≤16*B,actualRadiusAllowed432 r H C0 centers cc Rold x m:=by
  classical
  let M:=16*B
  let Q:=actualRadiusTestRoster432 r centers cc x
  let F:=Q.biUnion (actualRadiusForbidden432 H C0 M Rold x)
  have hF:F.card≤M:=by
    calc
      F.card≤∑q∈Q,(actualRadiusForbidden432 H C0 M Rold x q).card:=Finset.card_biUnion_le
      _≤∑_q∈Q,1:=Finset.sum_le_sum (fun q _=>actualRadiusOneForbidden432 H C0 M hC Rold x q)
      _=Q.card:=by simp
      _≤M:=by
        dsimp [Q,M]
        rw [actualRadiusRosterCard432]
        exact Nat.mul_le_mul_left _ hCount
  by_contra! h
  have hSub:Finset.range (M+1)⊆F:=by
    intro m hm
    have hM:m≤M:=by have hh:=Finset.mem_range.mp hm;omega
    have hb:=h m hM
    unfold actualRadiusAllowed432 at hb
    push_neg at hb
    obtain ⟨q,hq,hbad⟩:=hb
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hm,hbad⟩⟩
  have hh:=Finset.card_le_card hSub
  rw [Finset.card_range] at hh
  omega

/-- True FIRST allowed candidate (or default only on a malformed
input, ruled out on the original packing-supported center list). -/
def actualFirstRadiusTrial432 (r H C0 B:ℕ)(centers:Finset (Site n))
    (cc:Site n → ℕ)(Rold:Site n → ℕ)(x:Site n):ℕ:=by
  classical
  let good:=(Finset.range (16*B+1)).filter
    (actualRadiusAllowed432 r H C0 centers cc Rold x)
  exact if h:good.Nonempty then good.min' h else 0

theorem actualFirstRadiusTrialValid432 (r H C0 B:ℕ)(hC:0<C0)
    (centers:Finset (Site n))(cc:Site n → ℕ)(Rold:Site n → ℕ)(x:Site n)
    (hCount:(actualRadiusEarlier432 r centers cc x).card≤B):
    let m:=actualFirstRadiusTrial432 r H C0 B centers cc Rold x
    m≤16*B∧actualRadiusAllowed432 r H C0 centers cc Rold x m∧
    ∀l<m,¬actualRadiusAllowed432 r H C0 centers cc Rold x l:=by
  classical
  let good:=(Finset.range (16*B+1)).filter
    (actualRadiusAllowed432 r H C0 centers cc Rold x)
  obtain ⟨m,hm,hAllowed⟩:=actualRadiusCandidateExists432 r H C0 B hC centers cc Rold x hCount
  have hg:good.Nonempty:=⟨m,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),hAllowed⟩⟩
  have hmin:=Finset.min'_mem good hg
  change actualFirstRadiusTrial432 r H C0 B centers cc Rold x≤16*B ∧
    actualRadiusAllowed432 r H C0 centers cc Rold x
      (actualFirstRadiusTrial432 r H C0 B centers cc Rold x) ∧
    _
  unfold actualFirstRadiusTrial432
  rw [dif_pos hg]
  change good.min' hg ≤ 16*B ∧ actualRadiusAllowed432 r H C0 centers cc Rold x (good.min' hg) ∧ _
  have hG:=Finset.mem_filter.mp hmin
  refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hG.1),hG.2,?_⟩
  intro l hl hA
  have hle:l<16*B+1:=hl.trans (Finset.mem_range.mp hG.1)
  exact (not_lt_of_ge (Finset.min'_le good l
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle,hA⟩))) hl

/-- Exact radius schedule increasing through actual color count.
Same-color centers do not enter earlier tests, so simultaneous
update is the original rule. -/
def actualRadiusHistory432 (r H C0 B:ℕ)(centers:Finset (Site n))(cc:Site n → ℕ):
    ℕ → Site n → ℕ
  | 0,_=>H
  | k+1,x=>
      let old:=actualRadiusHistory432 r H C0 B centers cc k
      if x∈centers∧cc x=k then
        actualCandidateRadius432 H C0
          (actualFirstRadiusTrial432 r H C0 B centers cc old x)
      else old x

theorem actualChosenRadiusBounds432 (H C0 B m:ℕ)(hC:0<C0)
    (hRoom:2*C0*(16*B+1)≤H)(hm:m≤16*B):
    H+1≤actualCandidateRadius432 H C0 m∧actualCandidateRadius432 H C0 m≤2*H:=by
  unfold actualCandidateRadius432
  have hmul:2*C0*(m+1)≤2*C0*(16*B+1):=Nat.mul_le_mul_left _ (by omega)
  have hp:0<2*C0*(m+1):=Nat.mul_pos (Nat.mul_pos (by decide) hC) (by omega)
  have hu:2*C0*(m+1)≤H:=hmul.trans hRoom
  exact ⟨by omega,by omega⟩

#print axioms actualRadiusCandidateExists432
#print axioms actualFirstRadiusTrialValid432
#print axioms actualRadiusHistory432
end
end XuGap.ActualRepairInstructionOrbit851
