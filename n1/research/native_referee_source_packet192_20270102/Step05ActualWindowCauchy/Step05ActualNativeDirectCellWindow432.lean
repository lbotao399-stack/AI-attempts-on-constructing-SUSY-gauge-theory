import OriginalActualGeneratedSeedGeometry851
import Mathlib.Tactic
/-! The literal original native periodic sup-metric ball realizes the
same integer coordinate window directly on ZMod sites; this avoids the
unrelated old selected-matrix imports of the stored-site version. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
abbrev RawTopNativeDirectWindow432(P:ℕ):Type:=Fin 4→Fin (2*P+1)
def rawTopNativeDirectWindowCoord432(P:ℕ)(z:RawTopNativeDirectWindow432 P):Fin 4→ℤ:=
  fun i=>(z i).val-(P:ℤ)
theorem rawTopNativeDirectWindowCoordBound432(P:ℕ)(z:RawTopNativeDirectWindow432 P):
    ∀i,|rawTopNativeDirectWindowCoord432 P z i|≤(P:ℤ):=by
  intro i
  unfold rawTopNativeDirectWindowCoord432
  have h:((z i).val:ℤ)<(2*P+1:ℕ):=by exact_mod_cast (z i).isLt
  rw [abs_le]
  constructor <;> omega
variable {n:ℕ}[NeZero n]
local instance directWinMetric:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n

theorem rawTopNativeDirectLiftNoAlias432(P:ℕ)(hP:2*P<n)(x z:Fin 4→ℤ)
    (hx:∀j,|x j|≤(P:ℤ))(hz:∀j,|z j|≤(P:ℤ))
    (h:(fun j=>(x j:ZMod n))=(fun j=>(z j:ZMod n))):x=z:=by
  funext j
  have he:=congrFun h j
  obtain ⟨d,hd⟩:((n:ℤ)∣z j-x j):=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hAbs:|z j-x j|<(n:ℤ):=by
    have h1:=abs_le.mp (hx j)
    have h2:=abs_le.mp (hz j)
    have hP':2*(P:ℤ)<(n:ℤ):=by exact_mod_cast hP
    rw [abs_lt]
    constructor <;> linarith
  rw [hd,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤n)] at hAbs
  have hn:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd':|d|<1:=by
    by_contra! hh
    have hle:=mul_le_mul_of_nonneg_left hh hn.le
    linarith
  have hd0:d=0:=by rw [abs_lt] at hd';omega
  rw [hd0,mul_zero] at hd
  linarith

def rawTopNativeDirectWindowEmbed432(P:ℕ)(hP:2*P<n):RawTopNativeDirectWindow432 P↪NativeSite n where
  toFun z:=fun j=>(rawTopNativeDirectWindowCoord432 P z j:ZMod n)
  inj' z w h:=by
    have hv:=rawTopNativeDirectLiftNoAlias432 P hP _ _
      (rawTopNativeDirectWindowCoordBound432 P z) (rawTopNativeDirectWindowCoordBound432 P w) h
    funext i
    apply Fin.ext
    have hh:=congrFun hv i
    change ((z i).val:ℤ)-(P:ℤ)=((w i).val:ℤ)-(P:ℤ) at hh
    omega

theorem rawTopNativeDirectWindowCoversBall432(P:ℕ)(hn:2*P<n)(y:NativeSite n)
    (hy:dist (0:NativeSite n) y≤P):∃z:RawTopNativeDirectWindow432 P,rawTopNativeDirectWindowEmbed432 P hn z=y:=by
  let d:=XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (0:NativeSite n) y
  change (d:ℝ)≤(P:ℝ) at hy
  have hd:d≤P:=by exact_mod_cast hy
  obtain ⟨w,hw,hW⟩:=XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec (0:NativeSite n) y
  have hp(i:Fin 4):|w i|≤(P:ℤ):=(hW i).trans (by exact_mod_cast hd)
  let z:RawTopNativeDirectWindow432 P:=fun i=>⟨(w i+(P:ℤ)).toNat,by
    have h:=abs_le.mp (hp i)
    omega⟩
  have hz:rawTopNativeDirectWindowCoord432 P z=w:=by
    funext i
    have h:=abs_le.mp (hp i)
    change (((w i+(P:ℤ)).toNat:ℕ):ℤ)-(P:ℤ)=w i
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  refine ⟨z,?_⟩
  change (fun j=>(rawTopNativeDirectWindowCoord432 P z j:ZMod n))=y
  rw [hz]
  funext i
  have hh:=congrFun hw i
  change (0:ZMod n)+(w i:ZMod n)=y i at hh
  simpa only [zero_add] using hh

variable {A C:Type}
def rawTopNativeDirectCellWindow432(E:A≃NativeSite n×C)(P:ℕ)(hP:2*P<n):
    RawTopNativeDirectWindow432 P×C↪A where
  toFun p:=E.symm (rawTopNativeDirectWindowEmbed432 P hP p.1,p.2)
  inj' p q h:=by
    have hh:(rawTopNativeDirectWindowEmbed432 P hP p.1,p.2)=(rawTopNativeDirectWindowEmbed432 P hP q.1,q.2):=E.symm.injective h
    exact Prod.ext ((rawTopNativeDirectWindowEmbed432 P hP).injective (congrArg Prod.fst hh)) (congrArg (fun u:NativeSite n×C=>u.2) hh)

theorem rawTopNativeDirectCellWindowOutsideFar432(E:A≃NativeSite n×C)(P:ℕ)(hP:2*P<n)(p:A)
    (hp:∀q:RawTopNativeDirectWindow432 P×C,rawTopNativeDirectCellWindow432 E P hP q≠p):
    (P:ℝ)<dist (0:NativeSite n) (E p).1:=by
  by_contra! h
  obtain ⟨z,hz⟩:=rawTopNativeDirectWindowCoversBall432 P hP _ h
  apply hp (z,(E p).2)
  change E.symm (rawTopNativeDirectWindowEmbed432 P hP z,(E p).2)=p
  rw [hz,Prod.eta,Equiv.symm_apply_apply]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectLiftNoAlias432
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectWindowCoversBall432
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectCellWindowOutsideFar432
