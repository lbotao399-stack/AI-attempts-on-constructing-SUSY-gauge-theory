import Step05ActualRawTopAxialReadHull432
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
variable {n:ℕ}[NeZero n]

theorem rawTopCoordAdvance432(x:Site n)(i j:Fin 4):
    coord (advance x i) j=if j=i then coord x j+1 else coord x j:=by
  fin_cases i <;> fin_cases j <;> simp [coord,advance]

theorem rawTopCoordRetreat432(x:Site n)(i j:Fin 4):
    coord (retreat x i) j=if j=i then coord x j-1 else coord x j:=by
  fin_cases i <;> fin_cases j <;> simp [coord,retreat]

theorem rawTopSignedCoordStep432(x:Site n)(s:Step)(j:Fin 4):
    ZMod.finEquiv n (coord (stepEnd x s) j)=
      ZMod.finEquiv n (coord x j)+(signedNet [s] j:ZMod n):=by
  rcases s with i|i <;> by_cases h:j=i <;>
    simp [stepEnd,rawTopCoordAdvance432,rawTopCoordRetreat432,signedNet,h,eq_comm,sub_eq_add_neg]

theorem rawTopSignedCoordRoute432(x:Site n)(p:List Step)(j:Fin 4):
    ZMod.finEquiv n (coord (endSigned x p) j)=
      ZMod.finEquiv n (coord x j)+(signedNet p j:ZMod n):=by
  induction p generalizing x with
  | nil=>simp [endSigned,signedNet]
  | cons s p ih=>
    change ZMod.finEquiv n (coord (endSigned (stepEnd x s) p) j)=_
    rw [ih,rawTopSignedCoordStep432]
    rw [show s::p=[s]++p from rfl,signedNet_append]
    push_cast
    ring

theorem rawTopHullCoord432(o:Site n)(v:LiftVector)(j:Fin 4):
    ZMod.finEquiv n (coord (actualRawTopHullSite432 o v) j)=
      ZMod.finEquiv n (coord o j)+(v j:ZMod n):=by
  rw [actualRawTopHullSite432,rawTopSignedCoordRoute432,canonicalRoute_net]

/-- Original injective lifted short rectangle receipt follows
from coordinate width strictly below the actual period. -/
theorem rawTopLiftedHullInject432(o:Site n)(H:Finset LiftVector)
    (hWidth:∀v∈H,∀w∈H,∀j:Fin 4, |v j-w j|<(n:ℤ)):
    ∀v∈H,∀w∈H,actualRawTopHullSite432 o v=actualRawTopHullSite432 o w→v=w:=by
  intro v hv w hw hh
  funext j
  have h1:=rawTopHullCoord432 o v j
  have h2:=rawTopHullCoord432 o w j
  rw [hh,h2] at h1
  have hc:(v j:ZMod n)=(w j:ZMod n):=add_left_cancel h1.symm
  obtain ⟨z,hz⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub (v j) (w j) n).mp hc
  have hn:0<(n:ℤ):=by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have hbound:=abs_lt.mp (hWidth v hv w hw j)
  have hz0:z=0:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · have hmul:(n:ℤ)*z≤-(n:ℤ):=by
        calc _≤(n:ℤ)*(-1):=mul_le_mul_of_nonneg_left (by omega) hn.le
             _=-(n:ℤ):=by ring
      omega
    · have hmul:(n:ℤ)≤(n:ℤ)*z:=by
        calc _=(n:ℤ)*1:=by ring
             _≤_:=mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
  rw [hz0,mul_zero] at hz
  omega

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopSignedCoordRoute432
#print axioms Step17Source.Occupied.Marked.rawTopLiftedHullInject432
