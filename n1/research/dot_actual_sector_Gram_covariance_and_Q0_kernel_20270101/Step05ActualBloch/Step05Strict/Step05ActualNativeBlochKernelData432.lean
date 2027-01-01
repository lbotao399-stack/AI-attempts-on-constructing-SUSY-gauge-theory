import Step05ActualNativeBlochCellZero432
import Step05ActualNativeBlochNoiseKernel432

/-! Finite-cell actual centered flat curl/noise data. The geometric
sample offsets are the original numbered draw labels. At nonzero
Bloch character, the actual finite-cell kernel is the image of
the same gauge cochain and negative centered frame average. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open scoped BigOperators
abbrev RawTopBlochFine432(L:ℕ):=RawTopBlochCell432 L→Fin 4→ℂ
abbrev RawTopBlochJoint432 (L:ℕ) : Type := (RawTopBlochFine432 L) × ℂ

def rawTopBlochFineLift432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(a:RawTopBlochFine432 L):RawTopBlochCochain432:=
  fun x j=>rawTopBlochExtend432 L hL u (fun r=>a r j) x

theorem rawTopBlochFineCharacter432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)(a:RawTopBlochFine432 L):
    rawTopBlochCharacter432 L u (rawTopBlochFineLift432 L hL u a):=by
  intro x i j
  exact rawTopBlochCellExtendShift432 L hL u hu (fun r=>a r i) x j

theorem rawTopBlochCellCharacterUnique432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (q:RawTopBlochCoord432→ℂ)(hper:∀x i,q (rawTopBlochShift432 x i L)=u i*q x):
    q=rawTopBlochExtend432 L hL u (fun r=>q (rawTopBlochCellEmbed432 r)):=by
  let f:=fun x=>q x-rawTopBlochExtend432 L hL u (fun r=>q (rawTopBlochCellEmbed432 r)) x
  have hf:∀x j,f (rawTopBlochShift432 x j L)=u j*f x:=by
    intro x j
    unfold f
    rw [hper,rawTopBlochCellExtendShift432 L hL u hu]
    ring
  have h0:∀r:RawTopBlochCell432 L,f (rawTopBlochCellEmbed432 r)=0:=by
    intro r
    unfold f
    rw [rawTopBlochCellExtendEmbed432,sub_self]
  have hz:=rawTopBlochCellZero432 L hL u hu f hf h0
  funext x
  exact sub_eq_zero.mp (hz x)

def rawTopBlochGaugeData432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)
    (offset:D→RawTopBlochCoord432)(q:RawTopBlochCell432 L→ℂ):RawTopBlochJoint432 L:=
  let Q:=rawTopBlochExtend432 L hL u q
  (fun r j=>q r-Q (rawTopBlochShift432 (rawTopBlochCellEmbed432 r) j 1),
    -rawTopBlochSampleMean432 offset Q)

def rawTopBlochCurlData432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(a:RawTopBlochFine432 L)
    (r:RawTopBlochCell432 L)(i j:Fin 4):ℂ:=
  let x:=rawTopBlochCellEmbed432 r
  let A:=rawTopBlochFineLift432 L hL u a
  A x i+A (rawTopBlochShift432 x i 1) j-A (rawTopBlochShift432 x j 1) i-A x j

def rawTopBlochNoiseData432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)
    (offset:D→RawTopBlochCoord432)(p:RawTopBlochJoint432 L)(j:Fin 4):ℂ:=
  (1-u j)*p.2+rawTopBlochCenteredLine432 L offset (rawTopBlochFineLift432 L hL u p.1) j

theorem rawTopBlochKernelDataNontrivial432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (offset:D→RawTopBlochCoord432)(p:RawTopBlochJoint432 L)(hne:∃j,u j≠1)
    (hc:∀r i j,rawTopBlochCurlData432 L hL u p.1 r i j=0)
    (hn:∀j,rawTopBlochNoiseData432 L hL u offset p j=0):
    ∃q:RawTopBlochCell432 L→ℂ,rawTopBlochGaugeData432 L hL u offset q=p:=by
  let A:=rawTopBlochFineLift432 L hL u p.1
  have hper:rawTopBlochCharacter432 L u A:=rawTopBlochFineCharacter432 L hL u hu p.1
  have hclosed:=rawTopBlochCellCurlClosed432 L hL u hu A hper hc
  obtain ⟨q,hq,hqp,hχ⟩:=rawTopBlochNontrivialNoiseKernel432 L u offset A p.2 hclosed hper hne hn
  let q0:=fun r:RawTopBlochCell432 L=>q (rawTopBlochCellEmbed432 r)
  have hqeq:q=rawTopBlochExtend432 L hL u q0:=rawTopBlochCellCharacterUnique432 L hL u hu q hqp
  refine ⟨q0,Prod.ext ?_ ?_⟩
  · funext r j
    unfold rawTopBlochGaugeData432
    have he:=hq (rawTopBlochCellEmbed432 r) j
    change rawTopBlochExtend432 L hL u (fun r=>p.1 r j) (rawTopBlochCellEmbed432 r)=_ at he
    rw [rawTopBlochCellExtendEmbed432,hqeq] at he
    change q0 r-rawTopBlochExtend432 L hL u q0 (rawTopBlochShift432 (rawTopBlochCellEmbed432 r) j 1)=_
    rw [←hqeq]
    exact (hq (rawTopBlochCellEmbed432 r) j).symm.trans (rawTopBlochCellExtendEmbed432 L hL u (fun r=>p.1 r j) r)
  · unfold rawTopBlochGaugeData432
    rw [←hqeq,hχ]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochKernelDataNontrivial432
