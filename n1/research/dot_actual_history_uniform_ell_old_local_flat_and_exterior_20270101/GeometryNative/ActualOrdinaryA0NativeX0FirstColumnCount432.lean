import ActualOrdinaryA0NativeStationaryRectangleRootIncidence432
import ActualOrdinaryNativeStationaryRectangleOccurrenceCount432

/-! Actual native X0 first centered pair column occurrence count.
One original fine point, actual central member of its own coarse
root, all pair targets and one original ordered route axis ordinal.
Exact native geometric root×relative edge carrier, not a volume.
The original external numerical X0 path reader remains separate. -/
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

abbrev ActualA0NativeX0FirstPath432(i:Fin 4):Type:=
  Σ x:A0NativeSite432 N,Σ b:Rect,Σ π:FrameOrder,
    ActualRectAxisOccurrence432 n (actualA0NativeStationaryCentralMember432 step x) b i

def actualA0NativeX0FirstStoredEdge432(i:Fin 4)(q:ActualA0NativeX0FirstPath432 (N:=N) step i):Rect:=
  actualRectAxisStoredEdge432 n q.2.2.1
    (actualA0NativeStationaryCentralMember432 step q.1) q.2.1 i q.2.2.2

def actualA0NativeX0FirstStoredPhysicalPoint432(i:Fin 4)
    (q:ActualA0NativeX0FirstPath432 (N:=N) step i):A0NativeSite432 N:=
  fun k=>actualA0NativeCenteredRootSite432 step (actualA0NativeStationaryParent432 (M:=M) step q.1) k+
    (actualA0NativeStationaryRectangleLift432 step (actualA0NativeX0FirstStoredEdge432 step i q) k:ZMod N.val)

abbrev ActualA0NativeX0FirstPathHit432(i:Fin 4)(e:A0NativeSite432 N):Type:=
  {q:ActualA0NativeX0FirstPath432 (N:=N) step i//
    actualA0NativeX0FirstStoredPhysicalPoint432 (M:=M) step i q=e}

instance (i:Fin 4)(e:A0NativeSite432 N):Fintype (ActualA0NativeX0FirstPathHit432 (M:=M) step i e):=
  Fintype.ofFinite _

abbrev ActualA0NativeX0ColumnCarrier432(i:Fin 4)(e:A0NativeSite432 N):Type:=
  Σ π:FrameOrder,Σ yr:rootF e,ActualRectStoredEdgeHit432 n π i yr.val.2

include hNM

def actualA0NativeX0FirstPathHitEmbedding432(i:Fin 4)(e:A0NativeSite432 N):
    ActualA0NativeX0FirstPathHit432 (M:=M) step i e↪ActualA0NativeX0ColumnCarrier432 (M:=M) step i e where
  toFun q:=
    ⟨q.val.2.2.1,
      ⟨⟨(actualA0NativeStationaryParent432 (M:=M) step q.val.1,
          actualA0NativeX0FirstStoredEdge432 step i q.val),q.property⟩,
        ⟨⟨(actualA0NativeStationaryCentralMember432 step q.val.1,q.val.2.1),q.val.2.2.2⟩,rfl⟩⟩⟩
  inj':=by
    intro q q' he
    rcases q with ⟨⟨x,b,π,k⟩,hq⟩
    rcases q' with ⟨⟨x',b',π',k'⟩,hq'⟩
    have hπ:π=π':=congrArg Sigma.fst he
    have hy:actualA0NativeStationaryParent432 (M:=M) step x=
        actualA0NativeStationaryParent432 (M:=M) step x':=
      congrArg (fun z:ActualA0NativeX0ColumnCarrier432 (M:=M) step i e=>z.2.1.val.1) he
    have ha:actualA0NativeStationaryCentralMember432 step x=
        actualA0NativeStationaryCentralMember432 step x':=
      congrArg (fun z:ActualA0NativeX0ColumnCarrier432 (M:=M) step i e=>z.2.2.val.1.1) he
    have hb:b=b':=congrArg (fun z:ActualA0NativeX0ColumnCarrier432 (M:=M) step i e=>z.2.2.val.1.2) he
    have hkval:k.val=k'.val:=
      congrArg (fun z:ActualA0NativeX0ColumnCarrier432 (M:=M) step i e=>z.2.2.val.2.val) he
    have hx:x=x':=by
      funext j
      rw [←actualA0NativeStationaryCentralMemberCoord432 step hNM x j,
        ←actualA0NativeStationaryCentralMemberCoord432 step hNM x' j,hy,ha]
    subst π';subst x';subst b'
    have hk:k=k':=Fin.ext hkval
    subst k'
    rfl

theorem actualA0NativeX0ColumnCarrierCount432(i:Fin 4)(e:A0NativeSite432 N):
    Fintype.card (ActualA0NativeX0ColumnCarrier432 (M:=M) step i e)≤24*((2*P)/step.L+1)^4*n^5:=by
  rw [Fintype.card_sigma]
  calc
    _≤∑π:FrameOrder,Fintype.card (rootF e)*n^5:=by
      apply Finset.sum_le_sum
      intro π _
      rw [Fintype.card_sigma]
      calc
        _≤∑yr:rootF e,n^5:=Finset.sum_le_sum fun yr _=>actualRectStoredEdgeHitCount432 n π i yr.val.2
        _=_:=by simp [nsmul_eq_mul]
    _≤_:=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hp:Fintype.card FrameOrder=24:=by norm_num [FrameOrder,Fintype.card_perm]
      rw [hp,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (actualA0NativePhysicalRectangleRootIncidence432 step hNM e))

theorem actualA0NativeX0FirstPathColumnCount432(i:Fin 4)(e:A0NativeSite432 N):
    Fintype.card (ActualA0NativeX0FirstPathHit432 (M:=M) step i e)≤24*((2*P)/step.L+1)^4*n^5:=
  (Fintype.card_le_of_injective (actualA0NativeX0FirstPathHitEmbedding432 step hNM i e)
    (actualA0NativeX0FirstPathHitEmbedding432 step hNM i e).injective).trans
      (actualA0NativeX0ColumnCarrierCount432 step hNM i e)

theorem actualA0NativeX0FirstNormalizedColumnBound432(i:Fin 4)(e:A0NativeSite432 N):
    (Fintype.card (ActualA0NativeX0FirstPathHit432 (M:=M) step i e):ℝ)/((n:ℝ)^4*24)≤
      (n:ℝ)*((((2*P)/step.L+1)^4:ℕ):ℝ):=by
  have hn:0<(n:ℝ):=by positivity
  apply (div_le_iff₀ (by positivity)).mpr
  have hc:(Fintype.card (ActualA0NativeX0FirstPathHit432 (M:=M) step i e):ℝ)≤
    24*((((2*P)/step.L+1)^4:ℕ):ℝ)*(n:ℝ)^5:=by exact_mod_cast actualA0NativeX0FirstPathColumnCount432 step hNM i e
  exact hc.trans_eq (by ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0FirstPathHitEmbedding432
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0ColumnCarrierCount432
#print axioms Step17Source.Occupied.Marked.actualA0NativeX0FirstNormalizedColumnBound432
