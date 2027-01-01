import ActualOrdinaryA0NativeStationaryRectangle432

/-! Exact actual stationary J-fold ordered draw literal lift
multiplicity and central physical fibre. No replacement by
uniform distinct offsets. Native proof follows original X0 mean
multiplicity geometry, retaining raw tuple multiplicity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

abbrev ActualA0NativeOrderedDraw432(L J:ℕ):Type:=Fin J→Fin 4→Fin L

def actualA0NativeOrderedDrawOffset432(L J:ℕ)(d:ActualA0NativeOrderedDraw432 L J):LiftVector:=
  fun k=>∑j:Fin J,(((d j k).val:ℤ)-(((L-1)/2:ℕ):ℤ))

abbrev ActualA0NativeOrderedDrawLiftFiber432(L J:ℕ)(z:LiftVector):Type:=
  {d:ActualA0NativeOrderedDraw432 L J//actualA0NativeOrderedDrawOffset432 L J d=z}

instance (L J:ℕ)(z:LiftVector):Fintype (ActualA0NativeOrderedDrawLiftFiber432 L J z):=Fintype.ofFinite _

/-- True ordered draws with one fixed exact unwrapped offset.
Keep the full tail of the J-fold sample. The first digit is
determined by the actual sum in each coordinate. -/
def actualA0NativeOrderedDrawLiftFiberEmb432(L J:ℕ)(z:LiftVector):
    (ActualA0NativeOrderedDrawLiftFiber432 L (J+1) z)↪ActualA0NativeOrderedDraw432 L J where
  toFun d j k:=d.val j.succ k
  inj':=by
    intro a b he
    apply Subtype.ext
    funext j k
    cases j using Fin.cases with
    | zero=>
      have h:=congrFun (a.property.trans b.property.symm) k
      unfold actualA0NativeOrderedDrawOffset432 at h
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
      have ht:(∑i:Fin J,(((a.val i.succ k).val:ℤ)-(((L-1)/2:ℕ):ℤ)))=
          ∑i:Fin J,(((b.val i.succ k).val:ℤ)-(((L-1)/2:ℕ):ℤ)):=by
        apply Finset.sum_congr rfl
        intro i _
        have hh:=congrFun (congrFun he i) k
        change a.val i.succ k=b.val i.succ k at hh
        rw [hh]
      rw [ht] at h
      apply Fin.ext
      omega
    | succ j=>exact congrFun (congrFun he j) k

theorem actualA0NativeOrderedDrawLiftFiberCount432(L J:ℕ)(hJ:0<J)(z:LiftVector):
    Fintype.card (ActualA0NativeOrderedDrawLiftFiber432 L J z)≤L^(4*(J-1)):=by
  cases J with
  | zero=>omega
  | succ J=>
    have h:=Fintype.card_le_of_injective (actualA0NativeOrderedDrawLiftFiberEmb432 L J z)
      (actualA0NativeOrderedDrawLiftFiberEmb432 L J z).injective
    simpa [ActualA0NativeOrderedDraw432,Fintype.card_fun,Fintype.card_fin,←pow_mul] using h

theorem actualA0NativeOrderedDrawLiftWeight432(L J:ℕ)(hL:0<L)(hJ:0<J)(z:LiftVector):
    (1/(L:ℝ)^(4*J))*(Fintype.card (ActualA0NativeOrderedDrawLiftFiber432 L J z):ℝ)≤1/(L:ℝ)^4:=by
  have h:=actualA0NativeOrderedDrawLiftFiberCount432 L J hJ z
  have hLc:0<(L:ℝ):=by exact_mod_cast hL
  have hc:(Fintype.card (ActualA0NativeOrderedDrawLiftFiber432 L J z):ℝ)≤(L:ℝ)^(4*(J-1)):=by exact_mod_cast h
  have hpow:(L:ℝ)^(4*J)=(L:ℝ)^(4*(J-1))*(L:ℝ)^4:=by
    rw [←pow_add]
    congr 1
    omega
  rw [hpow]
  have h1:0<(L:ℝ)^(4*(J-1)):=by positivity
  field_simp [h1.ne',hLc.ne']
  nlinarith

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

abbrev ActualA0NativeCentralPhysicalFiber432(y:A0NativeSite432 M):Type:=
  {x:A0NativeSite432 N//actualA0NativeStationaryParent432 step x=y}
local notation "Central" y=>ActualA0NativeCentralPhysicalFiber432 (N:=N) step y

instance (y:A0NativeSite432 M):Fintype (Central y):=Fintype.ofFinite _

def actualA0NativeCentralFromResidue432(y:A0NativeSite432 M)(r:HistAlias step.L):A0NativeSite432 N:=
  fun k=>((step.L*(y k).val+(r k).val:ℕ):ZMod N.val)

include hNM

theorem actualA0NativeCentralFromResidueVal432(y:A0NativeSite432 M)(r:HistAlias step.L)(k:Fin 4):
    (actualA0NativeCentralFromResidue432 (N:=N) step y r k).val=step.L*(y k).val+(r k).val:=by
  unfold actualA0NativeCentralFromResidue432
  apply ZMod.val_natCast_of_lt
  have hy:(y k).val<M.val:=ZMod.val_lt _
  have hr:=(r k).isLt
  have ht:=Nat.mul_le_mul_left step.L (Nat.succ_le_of_lt hy)
  rw [hNM]
  simp only [Nat.mul_succ] at ht
  omega

theorem actualA0NativeCentralFromResidueParent432(y:A0NativeSite432 M)(r:HistAlias step.L):
    actualA0NativeStationaryParent432 step (actualA0NativeCentralFromResidue432 (N:=N) step y r)=y:=by
  funext k
  apply ZMod.val_injective
  rw [actualA0NativeStationaryParentVal432 step hNM,actualA0NativeCentralFromResidueVal432 step hNM,
    Nat.mul_add_div step.hL,Nat.div_eq_of_lt (r k).isLt,add_zero]

theorem actualA0NativeCentralFromResidueResidue432(y:A0NativeSite432 M)(r:HistAlias step.L):
    actualA0PhysicalResidueDigit432 step (actualA0NativeCentralFromResidue432 (N:=N) step y r)=r:=by
  funext k
  apply Fin.ext
  change (actualA0NativeCentralFromResidue432 (N:=N) step y r k).val%step.L=(r k).val
  rw [actualA0NativeCentralFromResidueVal432 step hNM,Nat.mul_add_mod,Nat.mod_eq_of_lt (r k).isLt]

def actualA0NativeCentralPhysicalFiberEquiv432(y:A0NativeSite432 M):
    (Central y)≃HistAlias step.L where
  toFun x:=actualA0PhysicalResidueDigit432 step x.val
  invFun r:=⟨actualA0NativeCentralFromResidue432 step y r,actualA0NativeCentralFromResidueParent432 step hNM y r⟩
  left_inv x:=by
    apply Subtype.ext
    apply actualA0NativePhysicalResidueInjectiveOnParent432 step hNM
    · rw [actualA0NativeCentralFromResidueParent432 step hNM,x.property]
    · exact actualA0NativeCentralFromResidueResidue432 step hNM _ _
  right_inv r:=actualA0NativeCentralFromResidueResidue432 step hNM _ _

theorem actualA0NativeCentralPhysicalFiberCount432(y:A0NativeSite432 M):
    Fintype.card (Central y)=step.L^4:=by
  rw [Fintype.card_congr (actualA0NativeCentralPhysicalFiberEquiv432 step hNM y)]
  simp [HistAlias,Fintype.card_fun]

/-- True sampled lifted mean replication cost: actual ordered
draw fibre, normalized by original L^(4J), times the exact actual
central physical fine-site count L^4 leaves no new factor. -/
theorem actualA0NativeStationaryMeanLiftReplication432(hJ:0<step.J)(y:A0NativeSite432 M)(z:LiftVector):
    (1/(step.L:ℝ)^(4*step.J))*(Fintype.card (ActualA0NativeOrderedDrawLiftFiber432 step.L step.J z):ℝ)*
      (Fintype.card (Central y):ℝ)≤1:=by
  have h:=actualA0NativeOrderedDrawLiftWeight432 step.L step.J step.hL hJ z
  rw [actualA0NativeCentralPhysicalFiberCount432 step hNM y]
  push_cast
  have hLc:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hL:0<(step.L:ℝ)^4:=pow_pos hLc _
  exact (mul_le_mul_of_nonneg_right h hL.le).trans_eq (by field_simp [hLc.ne'])

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeOrderedDrawLiftFiberCount432
#print axioms Step17Source.Occupied.Marked.actualA0NativeOrderedDrawLiftWeight432
#print axioms Step17Source.Occupied.Marked.actualA0NativeCentralPhysicalFiberCount432
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryMeanLiftReplication432
