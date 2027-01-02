import ActualOldNativeScheduledPairBorel432
import OriginalActualNativeGroupedPathPrice851
import OriginalActualNativePathEdit948
import Mathlib.Tactic
/-! Pointwise original local axial edge estimate via the actual
signed Stokes suffix. Only local square anchors are tested.
The rectangle gauge uses true ordered positive lifted paths,
not a global weak assumption or a stochastic new reference. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairedGaugeFrame851
open scoped Matrix BigOperators
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup

theorem actualOldNativeFrobChordPhysical432(u:SU2):
    XuGap.ActualNativeNonabelianPathStokes948.chord u 1=Real.sqrt 2*chord u:=by
  unfold XuGap.ActualNativeNonabelianPathStokes948.chord
  rw [XuGap.ActualNativeNonabelianPathStokes948.frob_trace]
  rw [XuGap.ActualU1AdjointAlgebraU01.fund_one]
  have he:(fundamental u-1)ᴴ*(fundamental u-1)=
      (1:Mat2)+1-(fundamental u)ᴴ-fundamental u:=by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      XuGap.ActualNativeNonabelianPathStokes948.fundamental_star_mul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul]
    abel
  rw [he]
  have ht:(Matrix.trace ((1:Mat2)+1-(fundamental u)ᴴ-fundamental u)).re=
      2*(2-traceReal (fundamental u)):=by
    simp [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_conjTranspose,Matrix.trace_one,traceReal]
    ring
  rw [ht,Real.sqrt_mul (by norm_num)]
  rfl

theorem actualOldNativeFrobChordRelBound432(u v:SU2):
    chord (u*v⁻¹)≤XuGap.ActualNativeNonabelianPathStokes948.chord u v:=by
  have h:=XuGap.ActualNativeNonabelianPathStokes948.chord_right u v v⁻¹
  rw [mul_inv_cancel,actualOldNativeFrobChordPhysical432] at h
  rw [←h]
  exact le_mul_of_one_le_left (by unfold chord;positivity)
    (Real.le_sqrt_of_sq_le (by norm_num))

theorem actualOldNativePositiveSuffixSquarePrice432 {n:ℕ}[NeZero n]
    (U:Config n)(x:Site n)(j:Fin 4)(p:List (Fin 4))(T:ℝ)(hT:0≤T)
    (hPlaquette:∀e∈actualRouteReads x (p.map Sum.inl),∀i:Fin 4,
      chord (plaquetteGroup U e.1 j i)≤T):
    signedSquarePrice U x (.inl j) (p.map Sum.inl)≤2*T*p.length:=by
  induction p generalizing x with
  | nil=>simp [signedSquarePrice]
  | cons i p ih=>
    simp only [List.map_cons,signedSquarePrice,List.length_cons,Nat.cast_add,Nat.cast_one]
    have h0:chord (plaquetteGroup U x j i)≤T:=hPlaquette (x,i) (by simp [actualRouteReads,stepStoredLink]) i
    have hF: squarePrice U x (.inl j) (.inl i)≤2*T:=by
      change ‖plaquette U x j i-1‖≤_
      have he:plaquette U x j i=fundamental (plaquetteGroup U x j i):=by
        simp [plaquette,plaquetteGroup,fund_mul,fund_inv,Matrix.mul_assoc,Matrix.star_eq_conjTranspose]
      rw [he]
      change XuGap.ActualNativeNonabelianPathStokes948.chord (plaquetteGroup U x j i) 1≤_
      rw [actualOldNativeFrobChordPhysical432]
      exact (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hT)
    have htail:∀e∈actualRouteReads (advance x i) (p.map Sum.inl),∀k:Fin 4,
        chord (plaquetteGroup U e.1 j k)≤T:=fun e he k=>hPlaquette e (by simp [actualRouteReads,stepEnd,he]) k
    have hh:=ih (advance x i) htail
    change squarePrice U x (.inl j) (.inl i)+signedSquarePrice U (advance x i) (.inl j) (p.map Sum.inl)≤_
    nlinarith only [hF,hh]

/-- True local axial ordered gauge with one common lower root:
p0 is the prefix through the j-axis block and p only the later
positive axis groups. At the neighboring site the exact original
axial path inserts the extra positive j step before this same suffix. -/
theorem actualOldNativeAxialEdgeWeakFromPlaquettes432 {n:ℕ}[NeZero n]
    (U:Config n)(g:Site n→SU2)(root x:Site n)(j:Fin 4)(p0:List Step)(p:List (Fin 4))
    (hx:endSigned root (p0++p.map Sum.inl)=x)
    (hg:g x=signedTransport U root (p0++p.map Sum.inl))
    (hg':g (advance x j)=signedTransport U root (p0++(.inl j)::p.map Sum.inl))
    (T:ℝ)(hT:0≤T)
    (hPlaquette:∀e∈actualRouteReads (endSigned root p0) (p.map Sum.inl),∀i:Fin 4,
      chord (plaquetteGroup U e.1 j i)≤T):
    chord (gaugeFrame g U (x,j))≤2*T*p.length:=by
  rw [gaugeFrame,hg,hg']
  have h:=signedStokesChord U (endSigned root p0) (.inl j) (p.map Sum.inl)
  have he:XuGap.ActualNativeNonabelianPathStokes948.chord
      (signedTransport U root (p0++p.map Sum.inl)*U (x,j))
      (signedTransport U root (p0++(.inl j)::p.map Sum.inl))≤
      signedSquarePrice U (endSigned root p0) (.inl j) (p.map Sum.inl):=by
    rw [signedTransport_append,signedTransport_append,mul_assoc,
      XuGap.ActualNativeNonabelianPathStokes948.chord_left,
      XuGap.ActualNativeSignedPathStokes948.chord_symm]
    rw [←hx,endSigned_append]
    exact h
  exact (actualOldNativeFrobChordRelBound432 _ _).trans (he.trans
    (actualOldNativePositiveSuffixSquarePrice432 U (endSigned root p0) j p T hT hPlaquette))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAxialEdgeWeakFromPlaquettes432

/-! Explicit proof-only axial gauge on a true lifted rectangle.
All digits are in [0,P], P<n; the lower root and native
canonical ordered route once determine the common gauge.
No periodic shortcut or global small field. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualOldNativeWeakSiteCoordInj432(x y:Site n)
    (h:∀i,actualOldNativeCoord432 x i=actualOldNativeCoord432 y i):x=y:=by
  exact siteCoordInjective x y h

abbrev ActualOldNativeWeakRectangleDigits432(P:ℕ):=Fin 4→Fin (P+1)

def actualOldNativeWeakRectangleRoute432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P):List Step:=
  canonicalRoute (fun i=>(a i).val)

def actualOldNativeWeakRectangleSite432(P:ℕ)(root:Site n)(a:ActualOldNativeWeakRectangleDigits432 P):Site n:=
  endSigned root (actualOldNativeWeakRectangleRoute432 P a)

theorem actualOldNativeWeakRectangleSiteInj432(P:ℕ)(hP:P<n)(root:Site n):
    Function.Injective (actualOldNativeWeakRectangleSite432 P root):=by
  intro a b h
  funext i
  apply Fin.ext
  have hh:=congrArg (fun x=>actualOldNativeCoord432 x i) h
  simp only [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
    actualOldNativeCoordEndSigned432,canonicalRoute_net,Int.cast_natCast,add_left_cancel_iff] at hh
  have he:=congrArg ZMod.val hh
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (show (a i).val<n by omega),
    Nat.mod_eq_of_lt (show (b i).val<n by omega)] using he

def actualOldNativeWeakRectangleGauge432(P:ℕ)(root:Site n)(U:Config n)(x:Site n):SU2:=
  if h:∃a:ActualOldNativeWeakRectangleDigits432 P,actualOldNativeWeakRectangleSite432 P root a=x
  then signedTransport U root (actualOldNativeWeakRectangleRoute432 P (Classical.choose h)) else 1

theorem actualOldNativeWeakRectangleGaugeAt432(P:ℕ)(hP:P<n)(root:Site n)(U:Config n)
    (a:ActualOldNativeWeakRectangleDigits432 P):
    actualOldNativeWeakRectangleGauge432 P root U (actualOldNativeWeakRectangleSite432 P root a)=
    signedTransport U root (actualOldNativeWeakRectangleRoute432 P a):=by
  unfold actualOldNativeWeakRectangleGauge432
  have h:∃b:ActualOldNativeWeakRectangleDigits432 P,actualOldNativeWeakRectangleSite432 P root b=
    actualOldNativeWeakRectangleSite432 P root a:=⟨a,rfl⟩
  rw [dif_pos h]
  rw [actualOldNativeWeakRectangleSiteInj432 P hP root (Classical.choose_spec h)]

def actualOldNativeWeakAxialPrefix432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):List Step:=
  if j=0 then axisRoute 0 (a 0).val else if j=1 then
    axisRoute 0 (a 0).val++axisRoute 1 (a 1).val else if j=2 then
    axisRoute 0 (a 0).val++axisRoute 1 (a 1).val++axisRoute 2 (a 2).val else
    actualOldNativeWeakRectangleRoute432 P a

def actualOldNativeWeakAxialSuffix432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):List (Fin 4):=
  if j=0 then List.replicate (a 1).val 1++List.replicate (a 2).val 2++List.replicate (a 3).val 3
  else if j=1 then List.replicate (a 2).val 2++List.replicate (a 3).val 3
  else if j=2 then List.replicate (a 3).val 3 else []

def actualOldNativeWeakRectangleAdvanceDigit432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(hj:(a j).val<P):ActualOldNativeWeakRectangleDigits432 P:=
  fun i=>if i=j then ⟨(a j).val+1,by omega⟩ else a i

theorem actualOldNativeWeakAxialSuffixLength432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):
    (actualOldNativeWeakAxialSuffix432 P a j).length≤3*P:=by
  fin_cases j <;> simp [actualOldNativeWeakAxialSuffix432] <;> omega

@[simp] theorem actualOldNativeWeakAxisRouteNat432(j:Fin 4)(k:ℕ):
    axisRoute j (k:ℤ)=List.replicate k (.inl j):=by
  have h:¬(k:ℤ)<0:=by omega
  simp [axisRoute,h]

@[simp] theorem actualOldNativeWeakAxisRouteNatSucc432(j:Fin 4)(k:ℕ):
    axisRoute j ((k:ℤ)+1)=List.replicate k (.inl j)++[.inl j]:=by
  calc
    _=axisRoute j ((k+1:ℕ):ℤ):=by rw [Int.natCast_succ]
    _=List.replicate (k+1) (.inl j):=actualOldNativeWeakAxisRouteNat432 j (k+1)
    _=_:=List.replicate_succ'

theorem actualOldNativeWeakAxialRouteSplit432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4):
    actualOldNativeWeakRectangleRoute432 P a=
    actualOldNativeWeakAxialPrefix432 P a j++(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl:=by
  fin_cases j <;> simp [actualOldNativeWeakRectangleRoute432,actualOldNativeWeakAxialPrefix432,
    actualOldNativeWeakAxialSuffix432,canonicalRoute,actualOldNativeWeakAxisRouteNat432,List.map_append,List.map_replicate,List.append_assoc]

theorem actualOldNativeWeakAxialRouteAdvance432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(hj:(a j).val<P):
    actualOldNativeWeakRectangleRoute432 P (actualOldNativeWeakRectangleAdvanceDigit432 P a j hj)=
    actualOldNativeWeakAxialPrefix432 P a j++(.inl j)::(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl:=by
  fin_cases j <;> simp [actualOldNativeWeakRectangleRoute432,actualOldNativeWeakRectangleAdvanceDigit432,
    actualOldNativeWeakAxialPrefix432,actualOldNativeWeakAxialSuffix432,canonicalRoute,
    actualOldNativeWeakAxisRouteNatSucc432,actualOldNativeWeakAxisRouteNat432,
    List.map_append,List.map_replicate,List.append_assoc,List.replicate_succ']

theorem actualOldNativeWeakRectangleAdvanceSite432(P:ℕ)(root:Site n)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(hj:(a j).val<P):
    actualOldNativeWeakRectangleSite432 P root (actualOldNativeWeakRectangleAdvanceDigit432 P a j hj)=
      advance (actualOldNativeWeakRectangleSite432 P root a) j:=by
  apply actualOldNativeWeakSiteCoordInj432
  intro i
  rw [actualOldNativeCoordAdvance432]
  simp only [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
    actualOldNativeCoordEndSigned432,canonicalRoute_net,actualOldNativeWeakRectangleAdvanceDigit432]
  by_cases h:i=j
  · subst i; simp [Int.cast_add,add_assoc]
  · simp [h,Ne.symm h,Int.cast_add,add_assoc]

theorem actualOldNativeWeakRectangleGaugeEdge432(P:ℕ)(hP:P<n)(root:Site n)(U:Config n)
    (a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4)(hj:(a j).val<P)
    (T:ℝ)(hT:0≤T)
    (hLocalSquares:∀e∈actualRouteReads (endSigned root (actualOldNativeWeakAxialPrefix432 P a j))
        ((actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl),∀i:Fin 4,
      chord (plaquetteGroup U e.1 j i)≤T):
    chord (gaugeFrame (actualOldNativeWeakRectangleGauge432 P root U) U
      (actualOldNativeWeakRectangleSite432 P root a,j))≤6*T*P:=by
  let g:=actualOldNativeWeakRectangleGauge432 P root U
  have hx:endSigned root (actualOldNativeWeakAxialPrefix432 P a j++
      (actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl)=actualOldNativeWeakRectangleSite432 P root a:=by
    rw [←actualOldNativeWeakAxialRouteSplit432]
    rfl
  have hg:g (actualOldNativeWeakRectangleSite432 P root a)=signedTransport U root
      (actualOldNativeWeakAxialPrefix432 P a j++(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl):=by
    rw [←actualOldNativeWeakAxialRouteSplit432]
    exact actualOldNativeWeakRectangleGaugeAt432 P hP root U a
  have hg':g (advance (actualOldNativeWeakRectangleSite432 P root a) j)=signedTransport U root
      (actualOldNativeWeakAxialPrefix432 P a j++(.inl j)::(actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl):=by
    rw [←actualOldNativeWeakRectangleAdvanceSite432 P root a j hj,
      ←actualOldNativeWeakAxialRouteAdvance432 P a j hj]
    exact actualOldNativeWeakRectangleGaugeAt432 P hP root U _
  exact (actualOldNativeAxialEdgeWeakFromPlaquettes432 U g root _ j _ _ hx hg hg' T hT hLocalSquares).trans
    (by have hh:=actualOldNativeWeakAxialSuffixLength432 P a j
        nlinarith only [mul_le_mul_of_nonneg_left (show ((actualOldNativeWeakAxialSuffix432 P a j).length:ℝ)≤3*P by exact_mod_cast hh) (show 0≤2*T by positivity)])

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakRectangleGaugeEdge432

/-! Every actual suffix read of the original axial one-edge
slide belongs to the same genuine lifted rectangle. The
proof uses the ordered prefix occurrence, not shortest routes,
and actual finite coordinate digits. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualOldNativePositiveReadPrefix432(x:Site n)(p:List (Fin 4))(e:Link n)
    (he:e∈actualRouteReads x (p.map Sum.inl)):
    ∃v w:List (Fin 4),p=v++w ∧ endSigned x (v.map Sum.inl)=e.1:=by
  induction p generalizing x with
  | nil=>simp [actualRouteReads] at he
  | cons i p ih=>
    simp only [List.map_cons,actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · subst e
      exact ⟨[],i::p,rfl,rfl⟩
    · obtain ⟨v,w,hvw,hend⟩:=ih (advance x i) he
      exact ⟨i::v,w,by simp [hvw],by simpa [endSigned,stepEnd] using hend⟩

theorem actualOldNativeWeakRectangleCountPos432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(i:Fin 4):
    (actualOldNativeWeakRectangleRoute432 P a).count (.inl i)=(a i).val:=by
  unfold actualOldNativeWeakRectangleRoute432 canonicalRoute
  fin_cases i <;> simp [actualOldNativeWeakAxisRouteNat432,List.count_append,stepCount_replicate]

theorem actualOldNativeWeakRectangleCountNeg432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(i:Fin 4):
    (actualOldNativeWeakRectangleRoute432 P a).count (.inr i)=0:=by
  unfold actualOldNativeWeakRectangleRoute432 canonicalRoute
  simp [actualOldNativeWeakAxisRouteNat432,List.count_append,stepCount_replicate]

theorem actualOldNativeWeakRectangleReadInside432(P:ℕ)(root:Site n)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(e:Link n)
    (he:e∈actualRouteReads (endSigned root (actualOldNativeWeakAxialPrefix432 P a j))
      ((actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl)):
    ∃b:ActualOldNativeWeakRectangleDigits432 P,actualOldNativeWeakRectangleSite432 P root b=e.1:=by
  let p0:=actualOldNativeWeakAxialPrefix432 P a j
  let p:=actualOldNativeWeakAxialSuffix432 P a j
  obtain ⟨v,w,hvw,hend⟩:=actualOldNativePositiveReadPrefix432 (endSigned root p0) p e he
  let u:=p0++v.map Sum.inl
  have hFull:actualOldNativeWeakRectangleRoute432 P a=u++w.map Sum.inl:=by
    rw [actualOldNativeWeakAxialRouteSplit432 P a j]
    change p0++p.map Sum.inl=u++w.map Sum.inl
    rw [hvw]
    simp [u,List.map_append,List.append_assoc]
  have hc(i:Fin 4):(u.count (.inl i))≤(a i).val:=by
    have h:=actualOldNativeWeakRectangleCountPos432 P a i
    rw [hFull,List.count_append] at h
    omega
  have hn(i:Fin 4):u.count (.inr i)=0:=by
    have h:=actualOldNativeWeakRectangleCountNeg432 P a i
    rw [hFull,List.count_append] at h
    omega
  let b:ActualOldNativeWeakRectangleDigits432 P:=fun i=>⟨u.count (.inl i),by have h:=hc i;omega⟩
  refine ⟨b,?_⟩
  have heu:endSigned root u=e.1:=by simpa [u,endSigned_append] using hend
  rw [←heu]
  apply actualOldNativeWeakSiteCoordInj432
  intro i
  simp only [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
    actualOldNativeCoordEndSigned432,canonicalRoute_net]
  have hb:(b i).val=(u.count (.inl i)):=rfl
  simp [hb,signedNet,hn]

theorem actualOldNativeWeakRectangleGaugeFromActualPlaquettes432(P:ℕ)(hP:P<n)
    (root:Site n)(U:Config n)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4)(hj:(a j).val<P)
    (T:ℝ)(hT:0≤T)
    (hPlaquette:∀b:ActualOldNativeWeakRectangleDigits432 P,∀i k:Fin 4,
      chord (plaquetteGroup U (actualOldNativeWeakRectangleSite432 P root b) i k)≤T):
    chord (gaugeFrame (actualOldNativeWeakRectangleGauge432 P root U) U
      (actualOldNativeWeakRectangleSite432 P root a,j))≤6*T*P:=by
  apply actualOldNativeWeakRectangleGaugeEdge432 P hP root U a j hj T hT
  intro e he i
  obtain ⟨b,hb⟩:=actualOldNativeWeakRectangleReadInside432 P root a j e he
  rw [←hb]
  exact hPlaquette b j i

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakRectangleGaugeFromActualPlaquettes432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairedGaugeFrame851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {m:ℕ}[NeZero m]
def actualOldNativeCommonRectangleLower432(D:ℕ)(center:Site m):Site m:=
 fromNativeSite (fun i=>toNativeSite center i-(D:ZMod m))
theorem actualOldNativeCommonRectangleCover432(D:ℕ)(center x:Site m)(d:LiftVector)
 (hd:∀i,toNativeSite center i+(d i:ZMod m)=toNativeSite x i)
 (hD:∀i,|d i|≤(D:ℤ)):
 ∃a:ActualOldNativeWeakRectangleDigits432 (2*D+1),
   actualOldNativeWeakRectangleSite432 (2*D+1) (actualOldNativeCommonRectangleLower432 D center) a=x ∧
   ∀j,(a j).val<2*D+1:=by
 let a:ActualOldNativeWeakRectangleDigits432 (2*D+1):=fun j=>
   ⟨(d j+(D:ℤ)).toNat,by have hh:=abs_le.mp (hD j);omega⟩
 have ha(j:Fin 4):((a j).val:ℤ)=d j+(D:ℤ):=by
   change (((d j+(D:ℤ)).toNat:ℕ):ℤ)=_
   exact Int.toNat_of_nonneg (by have hh:=abs_le.mp (hD j);omega)
 refine ⟨a,?_,?_⟩
 · apply siteCoordInjective
   intro j
   change actualOldNativeCoord432 (actualOldNativeWeakRectangleSite432 (2*D+1)
     (actualOldNativeCommonRectangleLower432 D center) a) j=actualOldNativeCoord432 x j
   unfold actualOldNativeWeakRectangleSite432 actualOldNativeWeakRectangleRoute432
   rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
   have hx:actualOldNativeCoord432 (actualOldNativeCommonRectangleLower432 D center) j=
      toNativeSite center j-(D:ZMod m):=by
     unfold actualOldNativeCoord432 actualOldNativeCommonRectangleLower432
     rw [fromNativeSiteCoord]
   rw [hx,ha,Int.cast_add,Int.cast_natCast]
   change toNativeSite center j-(D:ZMod m)+((d j:ZMod m)+(D:ZMod m))=toNativeSite x j
   rw [show toNativeSite center j-(D:ZMod m)+((d j:ZMod m)+(D:ZMod m))=
        toNativeSite center j+(d j:ZMod m) by ring]
   exact hd j
 · intro j
   have hh:=abs_le.mp (hD j)
   change (d j+(D:ℤ)).toNat<2*D+1
   omega
def actualOldNativeCommonRectangleGauge432(D:ℕ)(center:Site m)(U:Config m)(x:Site m):SU2:=
 (actualOldNativeWeakRectangleGauge432 (2*D+1) (actualOldNativeCommonRectangleLower432 D center) U x)⁻¹
theorem actualOldNativeCommonRectangleGaugeRead432(D:ℕ)(hM:2*D+1<m)(center:Site m)(U:Config m)
 (T:ℝ)(hT:0≤T)
 (hPlaquette:∀b:ActualOldNativeWeakRectangleDigits432 (2*D+1),∀i k:Fin 4,
      chord (plaquetteGroup U (actualOldNativeWeakRectangleSite432 (2*D+1)
       (actualOldNativeCommonRectangleLower432 D center) b) i k)≤T)
 (x:Site m)(j:Fin 4)(d:LiftVector)
 (hd:∀i,toNativeSite center i+(d i:ZMod m)=toNativeSite x i)
 (hD:∀i,|d i|≤(D:ℤ)):
 chord (gaugeFrame (fun y=>(actualOldNativeCommonRectangleGauge432 D center U y)⁻¹) U (x,j))≤6*T*(2*D+1):=by
 obtain ⟨a,ha,hja⟩:=actualOldNativeCommonRectangleCover432 D center x d hd hD
 rw [←ha]
 have h:=actualOldNativeWeakRectangleGaugeFromActualPlaquettes432 (2*D+1) hM
    (actualOldNativeCommonRectangleLower432 D center) U a j (hja j) T hT hPlaquette
 simpa [actualOldNativeCommonRectangleGauge432,Nat.cast_add,Nat.cast_mul] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonRectangleCover432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonRectangleGaugeRead432
