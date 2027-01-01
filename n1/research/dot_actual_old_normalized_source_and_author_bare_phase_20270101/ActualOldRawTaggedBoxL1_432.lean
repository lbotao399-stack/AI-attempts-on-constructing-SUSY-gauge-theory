import ActualOldRawTaggedCommonFrameChord432
import ActualOldSelectedBondBoxL1_432

/-! Actual moving RawGeo branch from the same copied lifted
geometry, evaluated on the current raw field. No substitution
of a separately chosen minimizer. True rectangular patch
bijection and sample member reentry identify the same finite
path and frame slots. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualCoarseBoxChord851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Edge][Fintype Face]
variable (L J p:ℕ)(hL:0<L)(hn:n=L*m)
variable (hodd:2*((L-1)/2)=L-1)(hp:0<p)(hpn:p≤n)
variable (hcap:(J+1)*((L-1)/2)≤(p-1)/2)
local notation "D" => ActualOldOffsetChoice432 L (J+1)
local notation "P" => ActualOldFramePatchIndex432 p
local instance : Nonempty (Fin 4→Fin L):=⟨fun _=>⟨0,hL⟩⟩
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Fin 4→Fin L)(Edge:=Edge)(Face:=Face) (J+1))
variable (hGL:G.L=L)
variable (eP:Patch≃P)
variable (hSite:∀y x,G.site y x=actualOldFramePatchSite432 (fineCenter L hL hn y) p (eP x))
variable (hMember:∀e d,
  eP (G.sampleLeft e (G.decode e d))=actualOldOrderedSamplePatch432 L J p hodd hp hcap d ∧
  eP (G.sampleRight e (G.decode e d))=actualOldOrderedSamplePatch432 L J p hodd hp hcap d)

theorem actualOldRawTaggedSampleBoxRead432(U:Config n)(a:Site m→TagA)(e:Link m)(d:D):
    let x:=actualOldOrderedSamplePatch432 L J p hodd hp hcap d
    let y':=advance e.1 e.2
    rawConnector432 G U a e (G.decode e d)=
      rawSelectedFrame432 G U a e.1 (eP.symm x)*
      signedTransport U (actualOldFramePatchSite432 (fineCenter L hL hn e.1) p x)
        (actualOldBondConnector432 L e)*
      (rawSelectedFrame432 G U a y' (eP.symm x))⁻¹:=by
  dsimp only
  have h1:G.sampleLeft e (G.decode e d)=eP.symm
      (actualOldOrderedSamplePatch432 L J p hodd hp hcap d):=
    (Equiv.eq_symm_apply _).2 (hMember e d).1
  have h2:G.sampleRight e (G.decode e d)=eP.symm
      (actualOldOrderedSamplePatch432 L J p hodd hp hcap d):=
    (Equiv.eq_symm_apply _).2 (hMember e d).2
  simp [rawConnector432,h1,h2,hGL,hSite,actualOldBondConnector432]

/-- Same exact actual raw selected connector, transformed with
the actual common axial frame. The physical frame estimate
is for THIS rawSelectedFrame, not an external fit. -/
theorem actualOldRawTaggedSampleBoxChord432
    (U:Config n)(a:Site m→TagA)(g:Site n→SU2)(c:Site m→SU2)(e:Link m)(d:D):
    let x:=actualOldOrderedSamplePatch432 L J p hodd hp hcap d
    let y:=e.1
    let z:=advance e.1 e.2
    let f:=fun y x=>chord ((c y)⁻¹*rawSelectedFrame432 G U a y (eP.symm x)*
      (g (actualOldFramePatchSite432 (fineCenter L hL hn y) p x))⁻¹)
    let s:=fun x=>chord (signedTransport (gaugeFrame g U)
      (actualOldFramePatchSite432 (fineCenter L hL hn y) p x) (actualOldBondConnector432 L e))
    chord (actualOldCommonFrame432 (c y) (c z) (rawConnector432 G U a e (G.decode e d)))≤
      f y x+s x+f z x:=by
  dsimp only
  rw [actualOldRawTaggedSampleBoxRead432 L J p hL hn hodd hp hcap G hGL eP hSite hMember]
  let x:=actualOldOrderedSamplePatch432 L J p hodd hp hcap d
  let y:=e.1
  let z:=advance e.1 e.2
  let a0:=(c y)⁻¹*rawSelectedFrame432 G U a y (eP.symm x)*
      (g (actualOldFramePatchSite432 (fineCenter L hL hn y) p x))⁻¹
  let a1:=(c z)⁻¹*rawSelectedFrame432 G U a z (eP.symm x)*
      (g (actualOldFramePatchSite432 (fineCenter L hL hn z) p x))⁻¹
  let v:=signedTransport (gaugeFrame g U) (actualOldFramePatchSite432 (fineCenter L hL hn y) p x)
    (actualOldBondConnector432 L e)
  have he:endSigned (actualOldFramePatchSite432 (fineCenter L hL hn y) p x)
      (actualOldBondConnector432 L e)=actualOldFramePatchSite432 (fineCenter L hL hn z) p x:=by
    rw [←actualOldSampleStartOnPatch432 L (J+1) p hL hn hodd hp hcap,
      ←actualOldSampleEndOnPatch432 L (J+1) p hL hn hodd hp hcap]
    rfl
  have hgroup:actualOldCommonFrame432 (c y) (c z)
      (rawSelectedFrame432 G U a y (eP.symm x)*
        signedTransport U (actualOldFramePatchSite432 (fineCenter L hL hn y) p x)
          (actualOldBondConnector432 L e)*(rawSelectedFrame432 G U a z (eP.symm x))⁻¹)=
      a0*v*a1⁻¹:=by
    dsimp [actualOldCommonFrame432,a0,v,a1]
    rw [gaugeFrameRoute,he]
    group
  rw [hgroup]
  have h1:=nativeChordMul (a0*v) a1⁻¹
  rw [nativeChordInv] at h1
  exact h1.trans (add_le_add_right (nativeChordMul a0 v) _)

/-- The final physical Qraw bound: both per-endpoint frame
L1 bounds are for the actual selected G branch; one actual
straight read set priced under the common axial gauge. -/
theorem actualOldRawTaggedBondBoxL1_432
    (U:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (g:Site n→SU2)(c:Site m→SU2)(e:Link m)
    (hδ:0<G.δQ)(hδ1:G.δQ<1)(Kf Kg Bsum:ℝ)
    (frameBound:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),
      (∑x:P,chord ((c y)⁻¹*rawSelectedFrame432 G U a y (eP.symm x)*
        (g (actualOldFramePatchSite432 (fineCenter L hL hn y) p x))⁻¹))≤
          Kf*(L:ℝ)^2*Bsum)
    (straightBound:
      (∑e'∈actualOldStraightPatchReadSet432 (fineCenter L hL hn e.1) p L e.2,
        chord (gaugeFrame g U e'))≤Kg*(L:ℝ)*Bsum):
    chord (actualOldCommonFrame432 (c e.1) (c (advance e.1 e.2))
        (rawPredictor432 G U a b hδ1.le e))≤
      (2/G.δQ)*(2*Kf+Kg)*((L:ℝ)^2)⁻¹*Bsum:=by
  classical
  let y:=e.1
  let z:=advance e.1 e.2
  let x:=actualOldOrderedSamplePatch432 L J p hodd hp hcap
  let f:=fun y x=>chord ((c y)⁻¹*rawSelectedFrame432 G U a y (eP.symm x)*
      (g (actualOldFramePatchSite432 (fineCenter L hL hn y) p x))⁻¹)
  let s:=fun x=>chord (signedTransport (gaugeFrame g U)
    (actualOldFramePatchSite432 (fineCenter L hL hn y) p x) (actualOldBondConnector432 L e))
  let w:=actualOldOffsetWeight432 L (J+1)
  have hsample:∀d:D,chord (actualOldCommonFrame432 (c y) (c z)
      (rawConnector432 G U a e (G.decode e d)))≤f y (x d)+s (x d)+f z (x d):=
    fun d=>actualOldRawTaggedSampleBoxChord432 L J p hL hn hodd hp hcap G hGL eP hSite hMember U a g c e d
  have hw:∀d,0≤w d:=fun d=>inv_nonneg.mpr (by positivity)
  have hleft:=actualOldSamplePatchL1_432 L J p hL hodd hp hcap (f y) (fun _=>Real.sqrt_nonneg _)
  have hright:=actualOldSamplePatchL1_432 L J p hL hodd hp hcap (f z) (fun _=>Real.sqrt_nonneg _)
  have hmid:=actualOldSamplePatchL1_432 L J p hL hodd hp hcap s (fun _=>Real.sqrt_nonneg _)
  have hstraight:∑u,s u≤Kg*(L:ℝ)^2*Bsum:=by
    have h:=actualOldStraightPatchChordIncidence432 (gaugeFrame g U) (fineCenter L hL hn y) p L hpn e.2
    refine h.trans ?_
    have hh:=mul_le_mul_of_nonneg_left straightBound (show 0≤(L:ℝ) by positivity)
    simpa [s,y,actualOldBondConnector432,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh
  have hfleft:∑u,f y u≤Kf*(L:ℝ)^2*Bsum:=frameBound y (by simp [y])
  have hfright:∑u,f z u≤Kf*(L:ℝ)^2*Bsum:=frameBound z (by simp [z])
  have hs:∑d:D,w d*chord (actualOldCommonFrame432 (c y) (c z)
      (rawConnector432 G U a e (G.decode e d)))≤
      (2*Kf+Kg)*((L:ℝ)^2)⁻¹*Bsum:=by
    calc
      _≤∑d:D,w d*(f y (x d)+s (x d)+f z (x d)):=
        Finset.sum_le_sum (fun d _=>mul_le_mul_of_nonneg_left (hsample d) (hw d))
      _≤((L:ℝ)^4)⁻¹*(Kf*(L:ℝ)^2*Bsum+Kg*(L:ℝ)^2*Bsum+Kf*(L:ℝ)^2*Bsum):=by
        simp only [mul_add,Finset.sum_add_distrib]
        linarith [hleft.trans (mul_le_mul_of_nonneg_left hfleft (by positivity : 0≤((L:ℝ)^4)⁻¹)),
          hright.trans (mul_le_mul_of_nonneg_left hfright (by positivity : 0≤((L:ℝ)^4)⁻¹)),
          hmid.trans (mul_le_mul_of_nonneg_left hstraight (by positivity : 0≤((L:ℝ)^4)⁻¹))]
      _=_:=by
        have h0:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
        field_simp [h0]
        <;> ring
  have hQ:=actualOldRawTaggedCommonFrameChord432 G U a b hδ hδ1 e (c y) (c z)
  have hs':(∑d:Fin (J+1)→(Fin 4→Fin L),
      actualOldUniformReference432 (Fin (J+1)→(Fin 4→Fin L)) d*
        chord (actualOldCommonFrame432 (c y) (c z) (rawConnector432 G U a e (G.decode e d))))≤
        (2*Kf+Kg)*((L:ℝ)^2)⁻¹*Bsum:=by
    exact hs
  exact hQ.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hs' (show 0≤2/G.δQ by positivity))

end Step17Source.Occupied.Marked
