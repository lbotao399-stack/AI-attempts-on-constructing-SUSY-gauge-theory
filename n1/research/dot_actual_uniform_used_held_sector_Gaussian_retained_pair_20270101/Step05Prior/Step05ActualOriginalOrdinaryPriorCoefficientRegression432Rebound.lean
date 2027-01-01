import Step05ActualOriginalOrdinaryDirectPriorJet432Rebound

/-! The direct fixed-row C3/C4 banks use actual transported physical
face leaves, not a numerical replacement for one gauge component.
This regression checks every finite coefficient convolution before
the lifted source sum. It does not assert convergence or analyticity. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

private def bankConv432 (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), a i * b (k-i)

private theorem bankTripleThree432 (a b c:ℕ→ℝ) (ha:a 0=0) (hb:b 0=0) (hc:c 0=0) :
    bankConv432 (bankConv432 a b) c 3 = a 1*b 1*c 1 := by
  norm_num [bankConv432, Finset.sum_range_succ, ha, hb, hc]

private theorem bankTripleFour432 (a b c:ℕ→ℝ) (ha:a 0=0) (hb:b 0=0) (hc:c 0=0) :
    bankConv432 (bankConv432 a b) c 4 =
      a 2*b 1*c 1+a 1*b 2*c 1+a 1*b 1*c 2 := by
  norm_num [bankConv432, Finset.sum_range_succ, ha, hb, hc]
  <;> ring

private theorem bankQuadFour432 (a b c d:ℕ→ℝ)
    (ha:a 0=0) (hb:b 0=0) (hc:c 0=0) (hd:d 0=0) :
    bankConv432 (bankConv432 (bankConv432 a b) c) d 4 = a 1*b 1*c 1*d 1 := by
  norm_num [bankConv432, Finset.sum_range_succ, ha, hb, hc, hd]

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopDirectC3LeafZero432 (A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(i:Fin 3):
    rawTopDirectC3Leaf432 N A x z f c i 0=0:=by
  exact rawTopPhysicalCovFaceCoeffZero432 A x (rawTopDirectC3Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)

theorem rawTopDirectC4LeafZero432 (A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(i:Fin 4):
    rawTopDirectC4Leaf432 N A x z f c i 0=0:=by
  exact rawTopPhysicalCovFaceCoeffZero432 A x (rawTopDirectC4Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)

def rawTopDirectC3Coefficient432 (A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(k:ℕ):ℝ:=
  bankConv432 (bankConv432 (rawTopDirectC3Leaf432 N A x z f c 0)
    (rawTopDirectC3Leaf432 N A x z f c 1)) (rawTopDirectC3Leaf432 N A x z f c 2) k

def rawTopDirectC4Coefficient432 (A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(k:ℕ):ℝ:=
  bankConv432 (bankConv432 (bankConv432 (rawTopDirectC4Leaf432 N A x z f c 0)
    (rawTopDirectC4Leaf432 N A x z f c 1)) (rawTopDirectC4Leaf432 N A x z f c 2))
    (rawTopDirectC4Leaf432 N A x z f c 3) k

theorem rawTopDirectC3CoeffThree432 (A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
    rawTopDirectC3Coefficient432 N A x z f c 3 = ∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i 1 := by
  unfold rawTopDirectC3Coefficient432
  rw [bankTripleThree432 _ _ _ (rawTopDirectC3LeafZero432 N A x z f c 0)
    (rawTopDirectC3LeafZero432 N A x z f c 1) (rawTopDirectC3LeafZero432 N A x z f c 2)]
  simp [Fin.prod_univ_succ, mul_assoc]

theorem rawTopDirectC3CoeffFour432 (A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
    rawTopDirectC3Coefficient432 N A x z f c 4 =
      ∑ j:Fin 3,∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i (if i=j then 2 else 1) := by
  unfold rawTopDirectC3Coefficient432
  rw [bankTripleFour432 _ _ _ (rawTopDirectC3LeafZero432 N A x z f c 0)
    (rawTopDirectC3LeafZero432 N A x z f c 1) (rawTopDirectC3LeafZero432 N A x z f c 2)]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ, mul_assoc, add_assoc]

theorem rawTopDirectC4CoeffFour432 (A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3):
    rawTopDirectC4Coefficient432 N A x z f c 4 = ∏i:Fin 4,rawTopDirectC4Leaf432 N A x z f c i 1 := by
  unfold rawTopDirectC4Coefficient432
  rw [bankQuadFour432 _ _ _ _ (rawTopDirectC4LeafZero432 N A x z f c 0)
    (rawTopDirectC4LeafZero432 N A x z f c 1) (rawTopDirectC4LeafZero432 N A x z f c 2)
    (rawTopDirectC4LeafZero432 N A x z f c 3)]
  simp [Fin.prod_univ_succ, mul_assoc]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopDirectC3CoeffThree432
#print axioms Step17Source.Occupied.Marked.rawTopDirectC3CoeffFour432
#print axioms Step17Source.Occupied.Marked.rawTopDirectC4CoeffFour432
