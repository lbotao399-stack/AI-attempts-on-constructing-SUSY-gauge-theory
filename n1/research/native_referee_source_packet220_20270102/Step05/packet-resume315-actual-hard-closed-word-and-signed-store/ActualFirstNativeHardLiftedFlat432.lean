import ActualFirstNativeOddHardSiteTwice432
import ActualFirstClosedSameLiftRootedBond432

/-! Actual one-grid MID cochain obtained from same raw doubled hard
two-link read at true odd roots. A signed MID step is two identical
raw signed steps; negative uses true predecessor twice. Thus actual
closed raw cochain gives closed MID and true protected Q1 straight
length 2L on the hard fine lattice, without independent MID fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeHardRoot432(x:Site N.val):Site (N*2).val:=
  (siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN x))

def actualFirstNativeHardMidScalar432(A:Cochain (N*2).val):Cochain N.val:=
  fun e=>A (actualFirstNativeHardRoot432 N cutF cutN e.1,e.2)+
    A (advance (actualFirstNativeHardRoot432 N cutF cutN e.1) e.2,e.2)

theorem actualFirstNativeHardRootAdvance432(x:Site N.val)(i:Fin 4):
    actualFirstNativeHardRoot432 N cutF cutN (advance x i)=
      advance (advance (actualFirstNativeHardRoot432 N cutF cutN x) i) i:=
  actualFirstNativeHardRootStepTwice432 N cutF cutN x i

theorem actualFirstNativeHardRootRetreat432(x:Site N.val)(i:Fin 4):
    actualFirstNativeHardRoot432 N cutF cutN (retreat x i)=
      retreat (retreat (actualFirstNativeHardRoot432 N cutF cutN x) i) i:=by
  have he:=actualFirstNativeHardRootAdvance432 N cutF cutN (retreat x i) i
  rw [advance_retreat] at he
  have ht:=congrArg (fun y=>retreat (retreat y i) i) he
  simpa [retreat_advance] using ht.symm

theorem actualFirstNativeHardRootSignedStep432(x:Site N.val)(s:Step):
    actualFirstNativeHardRoot432 N cutF cutN (stepEnd x s)=
      endSigned (actualFirstNativeHardRoot432 N cutF cutN x) [s,s]:=by
  cases s with
  | inl i=>exact actualFirstNativeHardRootAdvance432 N cutF cutN x i
  | inr i=>exact actualFirstNativeHardRootRetreat432 N cutF cutN x i

theorem actualFirstNativeHardMidSignedStepRead432(A:Cochain (N*2).val)(x:Site N.val)(s:Step):
    stepVal (actualFirstNativeHardMidScalar432 N cutF cutN A) x s=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN x) [s,s]:=by
  cases s with
  | inl i=>simp [stepVal,stepEnd,sumSigned,actualFirstNativeHardMidScalar432]
  | inr i=>
    simp [stepVal,stepEnd,sumSigned,actualFirstNativeHardMidScalar432,
      actualFirstNativeHardRootRetreat432,advance_retreat] <;> ring

def actualFirstHardExpandPath432(p:List Step):List Step:=p.flatMap (fun s=>[s,s])

theorem actualFirstHardExpandSignedEnd432(x:Site N.val)(p:List Step):
    endSigned (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p)=
      actualFirstNativeHardRoot432 N cutF cutN (endSigned x p):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change endSigned (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p)=
      actualFirstNativeHardRoot432 N cutF cutN (endSigned (stepEnd x s) p)
    rw [endSigned_append,←actualFirstNativeHardRootSignedStep432,ih]

theorem actualFirstHardExpandSignedRead432(A:Cochain (N*2).val)(x:Site N.val)(p:List Step):
    sumSigned (actualFirstNativeHardMidScalar432 N cutF cutN A) x p=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change stepVal (actualFirstNativeHardMidScalar432 N cutF cutN A) x s+
      sumSigned (actualFirstNativeHardMidScalar432 N cutF cutN A) (stepEnd x s) p=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p)
    rw [sumSigned_append,actualFirstNativeHardMidSignedStepRead432,ih,actualFirstNativeHardRootSignedStep432]

theorem actualFirstNativeHardClosedMID432(A:Cochain (N*2).val)
    (hCurl:∀x i j,curl A x i j=0):
    ∀x i j,curl (actualFirstNativeHardMidScalar432 N cutF cutN A) x i j=0:=by
  intro x i j
  let R:=actualFirstNativeHardRoot432 N cutF cutN x
  let B:=actualFirstNativeHardMidScalar432 N cutF cutN A
  have hl:SameLift ([.inl i,.inl i,.inl j,.inl j]:List Step)
      [.inl j,.inl j,.inl i,.inl i]:=by
    intro k; simp [List.count_cons] <;> omega
  have he:=actualFirstClosedSameLift432 A hCurl R _ _ hl
  have h1:=actualFirstHardExpandSignedRead432 N cutF cutN A x [.inl i,.inl j]
  have h2:=actualFirstHardExpandSignedRead432 N cutF cutN A x [.inl j,.inl i]
  change sumSigned B x [.inl i,.inl j]=sumSigned A R [.inl i,.inl i,.inl j,.inl j] at h1
  change sumSigned B x [.inl j,.inl i]=sumSigned A R [.inl j,.inl j,.inl i,.inl i] at h2
  rw [←h1,←h2] at he
  change curl B x i j=0
  simp [sumSigned,stepEnd,stepVal] at he
  unfold curl
  linarith

theorem actualFirstHardExpandStraight432(i:Fin 4)(L:ℕ):
    actualFirstHardExpandPath432 (List.replicate L (.inl i))=
      List.replicate (2*L) (.inl i):=by
  induction L with
  | zero=>rfl
  | succ L ih=>
    rw [List.replicate_succ]
    change (Sum.inl i)::(Sum.inl i)::actualFirstHardExpandPath432 (List.replicate L (.inl i))=_
    rw [ih,show 2*(L+1)=2*L+1+1 by omega,List.replicate_succ,List.replicate_succ]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualFirstNativeHardClosedProtectedStraight432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:Cochain (N*2).val)
    (hCurl:∀x i j,curl A x i j=0):
    actualFirstRecordRootedBondLinear432 D (actualFirstNativeHardMidScalar432 N cutF cutN A)=
      sumSigned A (actualFirstNativeHardRoot432 N cutF cutN D.rootL) (List.replicate (2*L) (.inl D.axis)):=by
  rw [actualFirstClosedProtectedRootedBond432 hL D _
    (actualFirstNativeHardClosedMID432 N cutF cutN A hCurl),
    actualFirstHardExpandSignedRead432,actualFirstHardExpandStraight432]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardClosedProtectedStraight432
