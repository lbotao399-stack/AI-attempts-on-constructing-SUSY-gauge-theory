import ActualFirstStationaryUncutWilsonJet432
import ActualFirstRawHardLinearRead432

/-! Actual first E1 Wilson face evaluated at true native raw hard
fine linear cochain. Signed elementary local edits are priced by
these very actual positive face rows, with orientation sign or
zero for equal directions, not by a different curvature bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {N:ℕ+}

/-- Actual stationary path integral equals the isolated exact raw
physical path read (both negative predecessor conventions same). -/
theorem actualStationaryLinearPathRead_rebind432 {K:ℕ+}
    (A:FirstStationaryPotential K)(c:Fin 3)(x:Paper.Lattice K)(p:List Step):
    actualStationaryLinearPathIntegral A c x p=
      actualPhysicalLinearPathRead432 A c x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s <;> simp [actualStationaryLinearPathIntegral,
      actualPhysicalLinearPathRead432,actualPhysicalLinearStepRead432,ih]

/-- The literal ordered expected two-form face key at its stored
positive orientation. The finite set is the same HistTwo source. -/
def actualFirstPositiveHistFace432 (i j:Fin 4)(h:i<j):HistTwo:=
  ⟨{i,j},by simp [Finset.card_pair,ne_of_lt h]⟩

theorem actualFirstPositiveHistFace_axes432 (i j:Fin 4)(h:i<j):
    orderedFaceAxis (actualFirstPositiveHistFace432 i j h) 0=i ∧
      orderedFaceAxis (actualFirstPositiveHistFace432 i j h) 1=j:=by
  classical
  let p:=actualFirstPositiveHistFace432 i j h
  have hp:p.val={i,j}:=rfl
  constructor
  · change p.val.min' _=i
    apply le_antisymm
    · apply Finset.min'_le
      simp [hp]
    · have hm:=Finset.min'_mem p.val (by rw [hp];simp)
      rw [hp] at hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with he|he
      · exact le_of_eq he.symm
      · rw [he]; exact h.le
  · change p.val.max' _=j
    apply le_antisymm
    · have hm:=Finset.max'_mem p.val (by rw [hp];simp)
      rw [hp] at hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with he|he
      · rw [he]; exact h.le
      · exact le_of_eq he
    · apply Finset.le_max'
      simp [hp]

theorem actualFirstUncutPositiveNativeCurl432 (cutHard:Paper.Lattice (N*2))
    (A:FirstStationaryPotential (N*2))(c:Fin 3)(x:Site (N*2).val)
    (i j:Fin 4)(h:i<j):
    curl (actualFirstRawHardNativeCochain432 cutHard A c) x i j=
      actualOrdinaryStationaryF1 A
        (siteEquiv (N*2) cutHard x,actualFirstPositiveHistFace432 i j h,c):=by
  obtain ⟨hi,hj⟩:=actualFirstPositiveHistFace_axes432 i j h
  rw [actualFirstRawHardNativeCurl432]
  unfold actualOrdinaryStationaryF1 actualOrdinaryStationaryPlaquette
  simp only [hi,hj,actualStationaryLinearPathRead_rebind432] <;> rfl

/-- For every actual signed local square edit, its absolute price
is one of the actual physical E1 positive fine curvature rows (or
zero for a degenerate same-axis square). No new generator. -/
theorem actualFirstUncutSignedSquarePhysicalCurl432 (cutHard:Paper.Lattice (N*2))
    (A:FirstStationaryPotential (N*2))(c:Fin 3)(x:Site (N*2).val)(s t:Step):
    let U:=actualFirstRawHardNativeCochain432 cutHard A c
    let y:=actualLinearSquareBase432 x s t
    |actualLinearSignedSquare432 U x s t|=0 ∨
      ∃ p:HistTwo,|actualLinearSignedSquare432 U x s t|=
        |actualOrdinaryStationaryF1 A (siteEquiv (N*2) cutHard y,p,c)|:=by
  dsimp
  rw [actualLinearSignedSquare_absCurl432]
  let i:=actualLinearSquareAxis432 s
  let j:=actualLinearSquareAxis432 t
  let y:=actualLinearSquareBase432 x s t
  let U:=actualFirstRawHardNativeCochain432 cutHard A c
  change |curl U y i j|=0 ∨ ∃p:HistTwo,|curl U y i j|=
    |actualOrdinaryStationaryF1 A (siteEquiv (N*2) cutHard y,p,c)|
  by_cases h:i=j
  · left
    simp [h,curl] <;> ring
  · by_cases hi:i<j
    · right
      exact ⟨actualFirstPositiveHistFace432 i j hi,by
        rw [actualFirstUncutPositiveNativeCurl432 cutHard A c y i j hi]⟩
    · have hj:j<i:=lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm h)
      have hswap:curl U y i j= -curl U y j i:=by unfold curl;ring
      right
      exact ⟨actualFirstPositiveHistFace432 j i hj,by
        rw [hswap,abs_neg,actualFirstUncutPositiveNativeCurl432 cutHard A c y j i hj]⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstUncutPositiveNativeCurl432
#print axioms Step17Source.Occupied.Marked.actualFirstUncutSignedSquarePhysicalCurl432
