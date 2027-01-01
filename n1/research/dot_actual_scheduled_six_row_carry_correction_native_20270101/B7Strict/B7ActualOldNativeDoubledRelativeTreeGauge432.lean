import B7ActualOldNativeDoubledParityTree432
import B7ActualOldRelativeGaugeSkewHaar432

/-! Literal relative tree gauge evaluated on the actual 2n field.
The recursion uses only the proof forest's original tree links. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

def treeDir (z:Site (2*n))(h:(Missing z).Nonempty) : Fin 4 :=
  (Missing z).min' h

theorem treeDir_is_tree (z:Site (2*n))(h:(Missing z).Nonempty) :
    rawTree (z,treeDir z h):=by
  unfold treeDir
  have hs:((Missing z).min' h)∈Missing z:=Finset.min'_mem _ _
  constructor
  · simpa [Missing] using hs
  · intro b hb
    by_contra hn
    exact (not_le_of_gt hb) (Finset.min'_le _ b (by simpa [Missing] using hn))

def relativeGaugeFuel (U:Config (2*n)) : ℕ→Site (2*n)→SU2
  | 0,_=>1
  | k+1,z=>if h:(Missing z).Nonempty then
      relativeGaugeFuel U k (advance z (treeDir z h))*(U (z,treeDir z h))⁻¹
    else 1

def relativeGaugeAt (U:Config (2*n)) (z:Site (2*n)) : SU2 :=
  relativeGaugeFuel U (Missing z).card z

theorem missing_node (x:Site n):Missing (siteNode x)=∅:=by
  ext a
  simp [Missing,node_odd]

theorem relativeGaugeAt_node (U:Config (2*n))(x:Site n) :
    relativeGaugeAt U (siteNode x)=1:=by
  simp [relativeGaugeAt,missing_node,relativeGaugeFuel]

theorem relativeGaugeAt_tree (U:Config (2*n))(e:Link (2*n))(he:rawTree e):
    relativeGaugeAt U e.1=relativeGaugeAt U (advance e.1 e.2)*(U e)⁻¹:=by
  have hh:(Missing e.1).Nonempty:=⟨e.2,by simpa [Missing] using he.1⟩
  obtain ⟨a,ha,huniq⟩:=rawTree_exists_unique e.1 hh
  have hdir:treeDir e.1 hh=e.2:=(huniq _ (treeDir_is_tree _ _)).trans (huniq _ he).symm
  have hm:e.2∈Missing e.1:=by simpa [Missing] using he.1
  have hlen:(Missing (advance e.1 e.2)).card+1=(Missing e.1).card:=by
    rw [rawTree_rank e he,Finset.card_erase_add_one hm]
  unfold relativeGaugeAt
  rw [←hlen,relativeGaugeFuel,dif_pos hh,hdir]

def relativeGaugeField (U:Config (2*n)) : Config (2*n) :=
  fun e=>relativeGaugeAt U e.1*U e*(relativeGaugeAt U (advance e.1 e.2))⁻¹

theorem relativeGaugeField_tree (U:Config (2*n))(e:Link (2*n))(he:rawTree e):
    relativeGaugeField U e=1:=by
  rw [relativeGaugeField,relativeGaugeAt_tree U e he]
  simp [mul_assoc]

theorem relativeGaugeField_center (U:Config (2*n)):
    centerLinks (relativeGaugeField U)=centerLinks U:=by
  funext e
  rcases e with ⟨x,a⟩
  simp only [centerLinks,relativeGaugeField,relativeGaugeAt_node,one_mul]
  rw [←siteNode_advance,relativeGaugeAt_node,inv_one,mul_one]
  simp [mul_assoc]

theorem relativeGaugeField_alpha (U:Config (2*n))(e:Link n):
    relativeGaugeField U (alpha e)=centerLinks U e:=by
  have he:=congrFun (relativeGaugeField_center U) e
  change relativeGaugeField U (alpha e)*relativeGaugeField U (delta e)=centerLinks U e at he
  rw [relativeGaugeField_tree U _ (delta_is_tree e),mul_one] at he
  exact he

end B7ActualOldNativeDoubledNode
