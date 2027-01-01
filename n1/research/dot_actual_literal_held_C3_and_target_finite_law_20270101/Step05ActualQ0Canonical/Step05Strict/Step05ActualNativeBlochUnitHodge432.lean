import Step05ActualNativeBlochKernelData432
import Step05ActualNativeClosedCochain432
import ActualOldReplicaCoordAdvanceCore432

/-! Trivial character of the same finite Bloch cell. The periodic
native Hodge primitive from the actual torus is applied to real
and imaginary parts, retaining the constant harmonic line. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualReplicaParent851
noncomputable section
open scoped BigOperators
variable {L:ℕ}[NeZero L]

def rawTopBlochUnitPhase432:Fin 4→ℂ:=fun _=>1

def rawTopBlochNativeCell432(x:Site L):RawTopBlochCell432 L:=fun i=>coord x i

def rawTopBlochNativeOfCell432(r:RawTopBlochCell432 L):Site L:=(r 0,r 1,r 2,r 3)

theorem rawTopBlochNativeCellInv432(r:RawTopBlochCell432 L):
    rawTopBlochNativeCell432 (rawTopBlochNativeOfCell432 r)=r:=by
  funext i
  fin_cases i <;> simp [rawTopBlochNativeCell432,rawTopBlochNativeOfCell432,coord]

theorem rawTopBlochNativeCellAdvance432(hL:0<L)(x:Site L)(j:Fin 4):
    rawTopBlochCellResidue432 L hL (rawTopBlochShift432 (rawTopBlochCellEmbed432 (rawTopBlochNativeCell432 x)) j 1)=
      rawTopBlochNativeCell432 (advance x j):=by
  funext i
  apply Fin.ext
  unfold rawTopBlochCellResidue432 rawTopBlochShift432 rawTopBlochCellEmbed432 rawTopBlochNativeCell432
  rw [coordAdvance]
  by_cases h:i=j
  · subst i
    simp only [if_true]
    simp [Fin.val_add,Fin.val_one,←Int.natCast_add,←Int.natCast_mod,Nat.add_mod_mod]
    norm_cast
  · have h':j≠i:=Ne.symm h
    simp only [if_neg h,if_neg h',add_zero]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (coord x i).isLt)]
    simp

theorem rawTopBlochUnitExtend432(hL:0<L)(f:RawTopBlochCell432 L→ℂ)(x:RawTopBlochCoord432):
    rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 f x=f (rawTopBlochCellResidue432 L hL x):=by
  simp [rawTopBlochExtend432,rawTopBlochCellPhase432,rawTopBlochUnitPhase432]

theorem rawTopBlochUnitNativeAdvance432(hL:0<L)(f:RawTopBlochCell432 L→ℂ)(x:Site L)(j:Fin 4):
    rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 f (rawTopBlochShift432 (rawTopBlochCellEmbed432 (rawTopBlochNativeCell432 x)) j 1)=
      f (rawTopBlochNativeCell432 (advance x j)):=by
  rw [rawTopBlochUnitExtend432,rawTopBlochNativeCellAdvance432]

theorem rawTopBlochUnitHodge432(hL:0<L)(a:RawTopBlochFine432 L)
    (hc:∀r i j,rawTopBlochCurlData432 L hL rawTopBlochUnitPhase432 a r i j=0):
    ∃q0:RawTopBlochCell432 L→ℂ,∃H:Fin 4→ℂ,
      ∀x i,rawTopBlochFineLift432 L hL rawTopBlochUnitPhase432 a x i=
        rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 q0 x-
          rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 q0 (rawTopBlochShift432 x i 1)+H i:=by
  let A:=rawTopBlochFineLift432 L hL rawTopBlochUnitPhase432 a
  let f:=fun e:Link L=>a (rawTopBlochNativeCell432 e.1) e.2
  have hcurl:∀x i j,f (x,i)+f (advance x i,j)-f (advance x j,i)-f (x,j)=0:=by
    intro x i j
    have hh:=hc (rawTopBlochNativeCell432 x) i j
    unfold rawTopBlochCurlData432 rawTopBlochFineLift432 at hh
    dsimp only at hh
    rw [rawTopBlochCellExtendEmbed432,rawTopBlochUnitNativeAdvance432,rawTopBlochUnitNativeAdvance432,
      rawTopBlochCellExtendEmbed432] at hh
    exact hh
  have hcre:∀x i j,curl (fun e=>Complex.re (f e)) x i j=0:=by
    intro x i j
    have hh:=congrArg Complex.re (hcurl x i j)
    simpa [curl] using hh
  have hcim:∀x i j,curl (fun e=>Complex.im (f e)) x i j=0:=by
    intro x i j
    have hh:=congrArg Complex.im (hcurl x i j)
    simpa [curl] using hh
  let q:=fun x:Site L=>(rawTopNativeCurlPrimitive432 (fun e=>Complex.re (f e)) x:ℂ)+
    Complex.I*(rawTopNativeCurlPrimitive432 (fun e=>Complex.im (f e)) x:ℂ)
  let H:=fun j:Fin 4=>(rawTopNativeCurlMean432 (fun e=>Complex.re (f e)) j:ℂ)+
    Complex.I*(rawTopNativeCurlMean432 (fun e=>Complex.im (f e)) j:ℂ)
  let q0:=fun r:RawTopBlochCell432 L=>q (rawTopBlochNativeOfCell432 r)
  let Q:=rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 q0
  have hn:∀x:Site L,∀i:Fin 4,f (x,i)=q x-q (advance x i)+H i:=by
    intro x i
    have h1:=rawTopNativeClosedCochain432 (fun e=>Complex.re (f e)) hcre x i
    have h2:=rawTopNativeClosedCochain432 (fun e=>Complex.im (f e)) hcim x i
    apply Complex.ext <;> simp [q,H,Complex.mul_re,Complex.mul_im,h1,h2]
  have hinv:∀x:Site L,rawTopBlochNativeOfCell432 (rawTopBlochNativeCell432 x)=x:=by
    intro x
    rcases x with ⟨x0,x1,x2,x3⟩
    simp [rawTopBlochNativeOfCell432,rawTopBlochNativeCell432,coord]
  refine ⟨q0,H,?_⟩
  intro x i
  let F:=fun x:RawTopBlochCoord432=>A x i-(Q x-Q (rawTopBlochShift432 x i 1)+H i)
  have hA:=rawTopBlochFineCharacter432 L hL rawTopBlochUnitPhase432 (by intro i; simp [rawTopBlochUnitPhase432]) a
  have hQ:∀x j,Q (rawTopBlochShift432 x j L)=Q x:=by
    intro x j
    have hh:=rawTopBlochCellExtendShift432 L hL rawTopBlochUnitPhase432 (by intro i; simp [rawTopBlochUnitPhase432]) q0 x j
    simpa [Q,rawTopBlochUnitPhase432] using hh
  have hF:∀x j,F (rawTopBlochShift432 x j L)=rawTopBlochUnitPhase432 j*F x:=by
    intro x j
    unfold F
    rw [rawTopBlochShiftComm432 x j i]
    change rawTopBlochFineLift432 L hL rawTopBlochUnitPhase432 a (rawTopBlochShift432 x j L) i - _ = _
    rw [hA,hQ,hQ]
    simp [rawTopBlochUnitPhase432,A]
  have hzero:∀r:RawTopBlochCell432 L,F (rawTopBlochCellEmbed432 r)=0:=by
    intro r
    let y:=rawTopBlochNativeOfCell432 r
    have hy:rawTopBlochNativeCell432 y=r:=rawTopBlochNativeCellInv432 r
    unfold F A rawTopBlochFineLift432 Q
    rw [rawTopBlochCellExtendEmbed432,rawTopBlochCellExtendEmbed432,←hy,rawTopBlochUnitNativeAdvance432]
    change f (y,i)-(q0 (rawTopBlochNativeCell432 y)-q0 (rawTopBlochNativeCell432 (advance y i))+H i)=0
    simp only [q0,hinv,hn,sub_self]
  exact sub_eq_zero.mp (rawTopBlochCellZero432 L hL rawTopBlochUnitPhase432 (by intro i; simp [rawTopBlochUnitPhase432]) F hF hzero x)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochUnitHodge432
