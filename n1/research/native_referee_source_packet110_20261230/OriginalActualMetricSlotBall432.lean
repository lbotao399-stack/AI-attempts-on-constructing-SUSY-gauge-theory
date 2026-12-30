import OriginalActualStoredFaceSelectorPrice851
import OriginalActualNativeH2OwnerJoin851
import OriginalActualNativeOwnerFineCount851

/-! True original U01 spin/color Slot ball, using the exact previously
proved native signed-lift site count, not a generic volume hypothesis. -/
namespace OriginalActualMetricSlotBall
open scoped BigOperators
open XuGap
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ} [NeZero n]
abbrev Slot := ActualFiniteSU2OverlapU01.Slot n

def slotAnchor (p:Slot (n:=n)):Site n :=
  ActualStoredFaceSelectorPrice851.anchor p.1

def slotDist (p q:Slot (n:=n)):ℕ := nativeSupDist (slotAnchor p) (slotAnchor q)

def slotBall (z:Slot (n:=n)) (b:ℕ) : Finset (Slot (n:=n)) :=
  Finset.univ.filter (fun p=>slotDist z p≤b)

omit [NeZero n] in
theorem slotEmbedding_injective :
    Function.Injective (fun p:Slot (n:=n)=>(slotAnchor p,p.2)) := by
  intro p q h
  apply Prod.ext
  · exact ActualStoredFaceSelectorPrice851.anchorInjective (congrArg Prod.fst h)
  · exact congrArg (fun x:Site n×(Fin 4×Fin 3)=>x.2) h

theorem slotDist_triangle (x y z:Slot (n:=n)) :
    slotDist x z≤slotDist x y+slotDist y z :=
  ActualNativeH2OwnerJoin851.nativeSupTriangle _ _ _

theorem slotDist_symm (x y:Slot (n:=n)) : slotDist x y=slotDist y x :=
  ActualNativeOwnerFineCount851.nativeSupSymm _ _

theorem slotDist_zero (x:Slot (n:=n)) : slotDist x x=0 := by
  classical
  unfold slotDist nativeSupDist
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  exact ⟨fun _=>0,by funext i; simp [torusShift],by simp⟩

theorem actualSlotBall_card (z:Slot (n:=n)) (b:ℕ):
    (slotBall z b).card ≤ (2*b+1)^4*12 := by
  classical
  let e:Slot (n:=n) ↪ Site n×(Fin 4×Fin 3) :=
    ⟨fun p=>(slotAnchor p,p.2),slotEmbedding_injective⟩
  have hsub:(slotBall z b).map e ⊆
      (actualSiteBall b (slotAnchor z)).product Finset.univ := by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp hy
    have hd:slotDist z p≤b:=(Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr ⟨distInBall b _ _ hd,Finset.mem_univ _⟩
  rw [←Finset.card_map e]
  apply (Finset.card_le_card hsub).trans
  change ((actualSiteBall b (slotAnchor z)) ×ˢ (Finset.univ:Finset (Fin 4×Fin 3))).card≤_
  rw [Finset.card_product,Finset.card_univ]
  have hb:=ballCard b (slotAnchor z)
  simpa using Nat.mul_le_mul_right 12 hb

end
end OriginalActualMetricSlotBall
#print axioms OriginalActualMetricSlotBall.slotEmbedding_injective
#print axioms OriginalActualMetricSlotBall.slotDist_triangle
#print axioms OriginalActualMetricSlotBall.slotDist_symm
#print axioms OriginalActualMetricSlotBall.slotDist_zero
#print axioms OriginalActualMetricSlotBall.actualSlotBall_card
