import ActualOldOrdinaryUncutFlatPhysicalRows432
import ActualOldRegisteredPhysicalFourierCaps432
import ActualOrdinaryPhysicalMeshDFT432

/-! Literal uncut native old same-level physical matrix acts on
each actual finite periodic mesh wave by its ORIGINAL Fourier
symbol. Absolute cover reindex plus exact integer endpoint
phase, no artificial sample/volume factor. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldNativePeriodicWave432(m:LiftVector)(x:Site N.val):ℂ:=
  actualPhysicalCenteredMeshWave432 N m 0 (toNativeSite x)

theorem actualOldNativeWaveLiftShift432(cut:Paper.Lattice N)(m z:LiftVector)(x:Site N.val):
    actualOldNativePeriodicWave432 m (endSigned x (canonicalRoute z))=
      actualOldNativePeriodicWave432 m x*
        Complex.exp (Complex.I*(dotLift (actualPhysicalMeshMomentum432 N m) z:ℂ)):=by
  unfold actualOldNativePeriodicWave432
  rw [←actualOldCanonicalSiteNativeLift432 cut x z]
  exact actualPhysicalCenteredMeshWaveShift432 m 0 (toNativeSite x) z

theorem actualOldNativeWaveNorm432(m:LiftVector)(x:Site N.val):
    ‖actualOldNativePeriodicWave432 m x‖=1:=by
  unfold actualOldNativePeriodicWave432 actualPhysicalCenteredMeshWave432
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

variable {A B:Type}(F:FlatSymbol A B)
theorem actualOldUncutCanonicalOneWave432(cut:Paper.Lattice N)(m:LiftVector)
    (hM:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox)
    (a:A)(b:B)(ca cb:Fin 3)(x:Site N.val)
    (hc:ContinuousOn (fun p=>F p a b) physicalMomentumBox)
    (hs:ActualPhysicalSymbolCoordSeam432 (fun p=>F p a b))
    (hR:∀p∈physicalMomentumBox,F (-p) a b=star (F p a b))
    (hAbs:Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient F z a b|)):
    (∑y:Site N.val,(actualOldUncutFlatCanonical432 F x y a b ca cb:ℂ)*
      actualOldNativePeriodicWave432 m y)=
      actualOldNativePeriodicWave432 m x*F (actualPhysicalMeshMomentum432 N m) a b*
        (if ca=cb then 1 else 0):=by
  classical
  let f:=fun z:LiftVector=>actualPhysicalFourierCoefficient F z a b
  let δ:ℂ:=if ca=cb then 1 else 0
  let ψ:=fun y:Site N.val=>actualOldNativePeriodicWave432 m y
  let g:=fun z:LiftVector=>((f z):ℂ)*Complex.exp
    (Complex.I*(dotLift (actualPhysicalMeshMomentum432 N m) z:ℂ))
  have hsum:HasSum g (F (actualPhysicalMeshMomentum432 N m) a b):=
    actualPhysicalSymbolFourierHasSum432 (fun p=>F p a b) hc hs hR hAbs
      ⟨actualPhysicalMeshMomentum432 N m,hM⟩
  have hSumm:∀y:Site N.val,Summable (fun z:LiftVector=>
      (if endSigned x (canonicalRoute z)=y then (f z:ℂ)*δ else 0)*ψ y):=by
    intro y
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases hz:endSigned x (canonicalRoute z)=y <;> by_cases hd:ca=cb <;>
      simp [hz,δ,hd,ψ,actualOldNativeWaveNorm432,Complex.norm_real,Real.norm_eq_abs,f]
  have he:∀y:Site N.val,(actualOldUncutFlatCanonical432 F x y a b ca cb:ℂ)*ψ y=
      ∑'z:LiftVector,(if endSigned x (canonicalRoute z)=y then (f z:ℂ)*δ else 0)*ψ y:=by
    intro y
    unfold actualOldUncutFlatCanonical432
    rw [Complex.ofReal_tsum,tsum_mul_right]
    congr 1
    funext z
    by_cases h:endSigned x (canonicalRoute z)=y <;> by_cases hd:ca=cb <;> simp [h,hd,f,δ]
  simp_rw [he]
  rw [←tsum_sum (fun y _=>hSumm y)]
  have hstrike:∀z:LiftVector,(∑y:Site N.val,(if endSigned x (canonicalRoute z)=y then (f z:ℂ)*δ else 0)*ψ y)=
      ψ x*g z*δ:=by
    intro z
    rw [Finset.sum_eq_single (endSigned x (canonicalRoute z))]
    · simp [ψ,actualOldNativeWaveLiftShift432 cut m z x,g]
      ring
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [hstrike]
  rw [tsum_mul_right,tsum_mul_left,hsum.tsum_eq]
  rfl
end
end Step17Source.Occupied.Marked
