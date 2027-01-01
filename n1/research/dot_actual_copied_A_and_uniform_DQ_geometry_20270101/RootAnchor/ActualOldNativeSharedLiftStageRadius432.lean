import ActualOldSharedProtectedSiteRadiusRebound432

/-! Exact uniform stage radius from the true shared protected lift
table. If the actual centered lift box has coordinate radius P, the
site path length is ≤4P and every ordered pair path length ≤8P.
Hence all original complete midpoint reads have length ≤L+12P,
and the flat local tree patch bound is at most 5L+12P, before the
physical period. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))

theorem actualOldNativeSharedLiftStageRadius432(P:ℕ)
    (hP:∀x i,|T.lift x i|≤(P:ℤ)):
    actualOldSharedSiteRadius432 N M L J T≤5*L+12*P:=by
  classical
  have hs:∀x:I,(canonicalRoute (T.lift x)).length≤4*P:=by
    intro x
    rw [canonicalRoute_length]
    calc
      _≤∑i:Fin 4,P:=Finset.sum_le_sum (fun i _=>by
        have h:=hP x i
        rw [←Int.natCast_natAbs] at h
        exact_mod_cast h)
      _=_:=by simp
  have hp:∀p:I×I×FrameOrder,(actualOrderedLiftRoute p.2.2 (T.lift p.2.1-T.lift p.1)).length≤8*P:=by
    intro p
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑i:Fin 4,2*P:=Finset.sum_le_sum (fun i _=>by
        have h1:=abs_le.mp (hP p.2.1 i)
        have h2:=abs_le.mp (hP p.1 i)
        have h:|(T.lift p.2.1-T.lift p.1) i|≤(2:ℤ)*P:=by
          change |T.lift p.2.1 i-T.lift p.1 i|≤(2:ℤ)*P
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at h
        exact_mod_cast h)
      _=_:=by simp <;> ring
  have hS:(Finset.univ.sup (fun x:I=>(canonicalRoute (T.lift x)).length))≤4*P:=Finset.sup_le (fun x _=>hs x)
  have hK:(Finset.univ.sup (fun p:I×I×FrameOrder=>(actualOrderedLiftRoute p.2.2 (T.lift p.2.1-T.lift p.1)).length))≤8*P:=
    Finset.sup_le (fun p _=>hp p)
  unfold actualOldSharedSiteRadius432
  omega

theorem actualOldNativeSharedRecordReadStageRadius432(P:ℕ)(hP:∀x i,|T.lift x i|≤(P:ℤ))
    (hL:0<L)(hNM:N.val=L*M.val)(b:Link M.val):
    let D:=actualFirstSharedSiteBondRecord432 N M L J T hL hNM b
    L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D≤5*L+12*P:=by
  have h:=actualOldNativeSharedLiftStageRadius432 N M L J T P hP
  rw [←actualOldSharedSiteRecordRadiusEq432 N M L J T hL hNM b] at h
  dsimp only
  unfold actualOldRecordTreePatchRadius432 at h
  omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedLiftStageRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRecordReadStageRadius432
