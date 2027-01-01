import ActualOrdinaryA0NativeX0FirstColumnCount432
import ActualOrdinaryA0NativeStationaryMeanLiftMultiplicity432

/-! Native actual weighted mean X0 column count: true coarse root,
lifted stored edge, ordered pair occurrence, actual fine central
site and original ordered J draw tuple are separate numbered labels.
No dedup or independent sample. Original external physical path
reader still separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open NativeRectOccurrence
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "n"=>2*P+1
local notation "Rect"=>ActualA0NativeStationaryRectangle432 step
local notation "rootF" e=>ActualA0NativePhysicalRectangleRootFiber432 (M:=M) step e
local notation "Draw"=>ActualA0NativeStationaryDraw432 step

abbrev ActualA0NativeX0MeanPath432(i:Fin 4):Type:=
  Σ x:A0NativeSite432 N,Σ d:Draw,Σ b:Rect,Σ π:FrameOrder,
    ActualRectAxisOccurrence432 n (actualA0NativeStationaryDrawMember432 step d) b i

def actualA0NativeX0MeanStoredEdge432(i:Fin 4)(q:ActualA0NativeX0MeanPath432 (N:=N) step i):Rect:=
  actualRectAxisStoredEdge432 n q.2.2.2.1
    (actualA0NativeStationaryDrawMember432 step q.2.1) q.2.2.1 i q.2.2.2.2

def actualA0NativeX0MeanStoredPhysicalPoint432(i:Fin 4)
    (q:ActualA0NativeX0MeanPath432 (N:=N) step i):A0NativeSite432 N:=
  fun k=>actualA0NativeCenteredRootSite432 step (actualA0NativeStationaryParent432 (M:=M) step q.1) k+
    (actualA0NativeStationaryRectangleLift432 step (actualA0NativeX0MeanStoredEdge432 step i q) k:ZMod N.val)

abbrev ActualA0NativeX0MeanPathHit432(i:Fin 4)(e:A0NativeSite432 N):Type:=
  {q:ActualA0NativeX0MeanPath432 (N:=N) step i//
    actualA0NativeX0MeanStoredPhysicalPoint432 (M:=M) step i q=e}

instance (i:Fin 4)(e:A0NativeSite432 N):Fintype (ActualA0NativeX0MeanPathHit432 (M:=M) step i e):=
  Fintype.ofFinite _

abbrev ActualA0NativeX0MeanColumnCarrier432(i:Fin 4)(e:A0NativeSite432 N):Type:=
  Σ π:FrameOrder,Σ yr:rootF e,
    Σ abk:ActualRectStoredEdgeHit432 n π i yr.val.2,
      ActualA0NativeCentralPhysicalFiber432 (N:=N) step yr.val.1×
      ActualA0NativeOrderedDrawLiftFiber432 step.L step.J
        (actualA0NativeStationaryRectangleLift432 step abk.val.1.1)

def actualA0NativeX0MeanPathHitEmbedding432(i:Fin 4)(e:A0NativeSite432 N):
    ActualA0NativeX0MeanPathHit432 (M:=M) step i e↪ActualA0NativeX0MeanColumnCarrier432 (M:=M) step i e where
  toFun q:=
    ⟨q.val.2.2.2.1,
      ⟨⟨(actualA0NativeStationaryParent432 (M:=M) step q.val.1,
          actualA0NativeX0MeanStoredEdge432 step i q.val),q.property⟩,
        ⟨⟨⟨(actualA0NativeStationaryDrawMember432 step q.val.2.1,q.val.2.2.1),q.val.2.2.2.2⟩,rfl⟩,
          (⟨q.val.1,rfl⟩,⟨q.val.2.1,(actualA0NativeStationaryDrawMemberLift432 step q.val.2.1).symm⟩)⟩⟩⟩
  inj':=by
    intro q q' he
    rcases q with ⟨⟨x,d,b,π,k⟩,hq⟩
    rcases q' with ⟨⟨x',d',b',π',k'⟩,hq'⟩
    have hπ:π=π':=congrArg Sigma.fst he
    have hx:x=x':=congrArg (fun z:ActualA0NativeX0MeanColumnCarrier432 (M:=M) step i e=>z.2.2.2.1.val) he
    have hd:d=d':=congrArg (fun z:ActualA0NativeX0MeanColumnCarrier432 (M:=M) step i e=>z.2.2.2.2.val) he
    have hb:b=b':=congrArg (fun z:ActualA0NativeX0MeanColumnCarrier432 (M:=M) step i e=>z.2.2.1.val.1.2) he
    have hkval:k.val=k'.val:=
      congrArg (fun z:ActualA0NativeX0MeanColumnCarrier432 (M:=M) step i e=>z.2.2.1.val.2.val) he
    subst x';subst d';subst b';subst π'
    have hk:k=k':=Fin.ext hkval
    subst k'
    rfl

include hNM

theorem actualA0NativeX0MeanPathColumnCount432(hJ:0<step.J)(i:Fin 4)(e:A0NativeSite432 N):
    Fintype.card (ActualA0NativeX0MeanPathHit432 (M:=M) step i e)≤
      24*((2*P)/step.L+1)^4*n^5*(step.L^4*step.L^(4*(step.J-1))):=by
  have h0:=Fintype.card_le_of_injective (actualA0NativeX0MeanPathHitEmbedding432 (M:=M) step i e)
    (actualA0NativeX0MeanPathHitEmbedding432 (M:=M) step i e).injective
  apply h0.trans
  let D:=step.L^4*step.L^(4*(step.J-1))
  rw [Fintype.card_sigma]
  calc
    _≤∑π:FrameOrder,Fintype.card (rootF e)*(n^5*D):=by
      apply Finset.sum_le_sum
      intro π _
      rw [Fintype.card_sigma]
      calc
        _≤∑yr:rootF e,n^5*D:=by
          apply Finset.sum_le_sum
          intro yr _
          rw [Fintype.card_sigma]
          calc
            _≤∑abk:ActualRectStoredEdgeHit432 n π i yr.val.2,D:=by
              apply Finset.sum_le_sum
              intro abk _
              rw [Fintype.card_prod,actualA0NativeCentralPhysicalFiberCount432 step hNM]
              exact Nat.mul_le_mul_left _ (actualA0NativeOrderedDrawLiftFiberCount432 step.L step.J hJ _)
            _=Fintype.card (ActualRectStoredEdgeHit432 n π i yr.val.2)*D:=by simp [nsmul_eq_mul]
            _≤_:=Nat.mul_le_mul_right D (actualRectStoredEdgeHitCount432 n π i yr.val.2)
        _=_:=by simp [nsmul_eq_mul]
    _≤_:=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hp:Fintype.card FrameOrder=24:=by norm_num [FrameOrder,Fintype.card_perm]
      rw [hp,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (actualA0NativePhysicalRectangleRootIncidence432 step hNM e)))

theorem actualA0NativeX0MeanNormalizedColumnBound432(hJ:0<step.J)(i:Fin 4)(e:A0NativeSite432 N):
    (Fintype.card (ActualA0NativeX0MeanPathHit432 (M:=M) step i e):ℝ)/
      ((n:ℝ)^4*24*(step.L:ℝ)^(4*step.J))≤
      (n:ℝ)*((((2*P)/step.L+1)^4:ℕ):ℝ):=by
  have hn:0<(n:ℝ):=by positivity
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  apply (div_le_iff₀ (by positivity)).mpr
  have hc:(Fintype.card (ActualA0NativeX0MeanPathHit432 (M:=M) step i e):ℝ)≤
    24*((((2*P)/step.L+1)^4:ℕ):ℝ)*(n:ℝ)^5*((step.L:ℝ)^4*(step.L:ℝ)^(4*(step.J-1))):=by
      exact_mod_cast actualA0NativeX0MeanPathColumnCount432 step hNM hJ i e
  rw [←pow_add,show 4+4*(step.J-1)=4*step.J by omega] at hc
  exact hc.trans_eq (by ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0MeanPathHitEmbedding432
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0MeanPathColumnCount432
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0MeanNormalizedColumnBound432
