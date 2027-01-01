import OriginalActualNativeFaceSelectorBall851
import Mathlib.Tactic

/-! Finite original face-boundary coordinate extension by the same
McShane cone formula, on the literal integer lift. No continuous
choice: compact group fill uses this finite minimum only. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

def actualBoundaryL1432 (x y:Index):ℝ:=∑j:Fin 4,|(x j-y j:ℤ):ℝ|

theorem actualBoundaryL1Nonneg432 (x y:Index):0≤actualBoundaryL1432 x y:=by
  unfold actualBoundaryL1432;positivity

theorem actualBoundaryL1Self432 (x:Index):actualBoundaryL1432 x x=0:=by
  simp [actualBoundaryL1432]

theorem actualBoundaryL1Symm432 (x y:Index):
    actualBoundaryL1432 x y=actualBoundaryL1432 y x:=by
  unfold actualBoundaryL1432
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  exact abs_sub_comm _ _

theorem actualBoundaryL1Triangle432 (x y z:Index):
    actualBoundaryL1432 x z≤actualBoundaryL1432 x y+actualBoundaryL1432 y z:=by
  unfold actualBoundaryL1432
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  push_cast
  calc
    |(x j:ℝ)-(z j:ℝ)|=|((x j:ℝ)-(y j:ℝ))+((y j:ℝ)-(z j:ℝ))|:=by ring_nf
    _≤|(x j:ℝ)-(y j:ℝ)|+|(y j:ℝ)-(z j:ℝ)|:=abs_add_le _ _

def actualFiniteConeValues432 (B:Finset Index)(f:Index→ℝ)(L:ℝ)(x:Index):Finset ℝ:=by
  classical
  exact B.image (fun b=>f b+L*actualBoundaryL1432 x b)

def actualFiniteConeExtend432 (B:Finset Index)(hB:B.Nonempty)
    (f:Index→ℝ)(L:ℝ)(x:Index):ℝ:=
  (actualFiniteConeValues432 B f L x).min' (hB.image _)

theorem actualFiniteConeAtBoundary432 (B:Finset Index)(hB:B.Nonempty)
    (f:Index→ℝ)(L:ℝ)
    (h:∀x∈B,∀y∈B,|f x-f y|≤L*actualBoundaryL1432 x y)
    (x:Index)(hx:x∈B):actualFiniteConeExtend432 B hB f L x=f x:=by
  classical
  unfold actualFiniteConeExtend432
  apply le_antisymm
  · have hh:f x∈actualFiniteConeValues432 B f L x:=by
      exact Finset.mem_image.mpr ⟨x,hx,by simp [actualBoundaryL1Self432]⟩
    exact Finset.min'_le _ _ hh
  · obtain ⟨b,hb,he⟩:=Finset.mem_image.mp
      (Finset.min'_mem (actualFiniteConeValues432 B f L x) (hB.image _))
    have hb':f x-f b≤L*actualBoundaryL1432 x b:=(abs_le.mp (h x hx b hb)).2
    rw [←he]
    linarith

theorem actualFiniteConeLipschitz432 (B:Finset Index)(hB:B.Nonempty)
    (f:Index→ℝ)(L:ℝ)(hL:0≤L)(x y:Index):
    |actualFiniteConeExtend432 B hB f L x-actualFiniteConeExtend432 B hB f L y|≤
      L*actualBoundaryL1432 x y:=by
  classical
  have oneSide:∀u v:Index,actualFiniteConeExtend432 B hB f L u-
      actualFiniteConeExtend432 B hB f L v≤L*actualBoundaryL1432 u v:=by
    intro u v
    unfold actualFiniteConeExtend432
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp
      (Finset.min'_mem (actualFiniteConeValues432 B f L v) (hB.image _))
    have hCandidate:f b+L*actualBoundaryL1432 u b∈actualFiniteConeValues432 B f L u:=
      Finset.mem_image.mpr ⟨b,hb,rfl⟩
    have hMin:=Finset.min'_le _ _ hCandidate
    have hTri:=mul_le_mul_of_nonneg_left (actualBoundaryL1Triangle432 u v b) hL
    rw [←he]
    linarith
  refine abs_le.mpr ⟨?_,oneSide x y⟩
  have h:=oneSide y x
  rw [actualBoundaryL1Symm432 y x] at h
  linarith

#print axioms actualFiniteConeAtBoundary432
#print axioms actualFiniteConeLipschitz432
end
end XuGap.ActualRepairInstructionOrbit851
