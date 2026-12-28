import XuGap.ActualFiniteBandUltralimitNativePlateauProduct
import XuGap.ActualFiniteBandUltralimitNativeOperatorAlgebra
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

def nativeBoundedBlock (B : NativeCutBlocks S e) (l m : ℕ) : NativeBoundedMap S e where
  data := B.data l m
  cost := nativeBlockBound S e B l m
  normBound := nativeBlock_bound S e B l m
  band := nativeBlock_band S e B l m

theorem nativeBoundedBlock_limit (B : NativeCutBlocks S e) (l m : ℕ) :
    (nativeBoundedBlock S e B l m).limit U S e he = nativeLimitBlock U S e he B l m := rfl

def nativeBoundedSymbol (f : FourMomentum → ℂ) (hf : BoundedSymbol f) (K : ℝ)
    (hk : ∀ p, ‖f p‖ ≤ K) : NativeBoundedMap S e where
  data n := S.read (auxSymbol f (e n))
  cost := K
  normBound n := S.cost (auxSymbol_bounded hf (e n)) K (fun p => hk _)
  band L hL := ⟨L,hL,fun n v hv => by
    have hc : Commute (S.read (auxSymbol f (e n))) (S.cut (e n*L)) := by
      change S.read _ * S.read _ = S.read _ * S.read _
      rw [← S.mul (auxSymbol_bounded hf _) (energySymbol_bounded _),
        ← S.mul (energySymbol_bounded _) (auxSymbol_bounded hf _)]
      exact congrArg S.read (funext fun _ => mul_comm _ _)
    have h := DFunLike.congr_fun hc.eq v
    change S.read _ (S.cut (e n*L) v) = _ at h
    rw [hv] at h
    exact h.symm⟩

theorem nativeBoundedSymbol_limit (f : FourMomentum → ℂ) (hf : BoundedSymbol f) (K : ℝ)
    (hk : ∀ p, ‖f p‖ ≤ K) :
    (nativeBoundedSymbol S e f hf K hk).limit U S e he = auxRead U S e he f hf K hk := rfl

def NativeBoundedMap.scale (A : NativeBoundedMap S e) (z : ℂ) : NativeBoundedMap S e where
  data i := z • A.data i
  cost := ‖z‖*A.cost
  normBound i := (ContinuousLinearMap.opNorm_smul_le z (A.data i)).trans
    (mul_le_mul_of_nonneg_left (A.normBound i) (norm_nonneg z))
  band L hL := by
    obtain ⟨M,hM,hA⟩ := A.band L hL
    refine ⟨M,hM,fun i v hv => ?_⟩
    rw [ContinuousLinearMap.smul_apply,map_smul,hA i v hv]

theorem NativeBoundedMap.scale_limit (A : NativeBoundedMap S e) (z : ℂ) :
    (A.scale S e z).limit U S e he = z • A.limit U S e he := by
  apply hilbert_ext_embed
  intro u
  unfold NativeBoundedMap.limit
  simp only [ContinuousLinearMap.smul_apply,mapHilbert_embed,← map_smul]
  congr 1

def nativePlateauProductBlock (B D : NativeCutBlocks S e) (l n m : ℕ) : NativeBoundedMap S e :=
  NativeBoundedMap.product S e (nativeBoundedBlock S e B l (n+2))
    (NativeBoundedMap.product S e (nativeBoundedSymbol S e (upperEnergyRamp n 0) (upperEnergyRamp_bounded n 0) 1
      (upperEnergyRamp_bounds n 0)) (nativeBoundedBlock S e D (n+2) m))

theorem nativePlateauProductBlock_limit (hp : ∀ n, 0 < e n)
    (B D : NativeCutBlocks S e) (l n m : ℕ) :
    (nativePlateauProductBlock S e B D l n m).limit U S e he =
      nativeLimitBlock U S e he B l (n+2) *
        (actualEnergyPlateau (actualJointSpectrum U S e he hp) n *
        nativeLimitBlock U S e he D (n+2) m) := by
  let A := nativeBoundedBlock S e B l (n+2)
  let P := nativeBoundedSymbol S e (upperEnergyRamp n 0) (upperEnergyRamp_bounded n 0) 1
    (upperEnergyRamp_bounds n 0)
  let G := nativeBoundedBlock S e D (n+2) m
  let PG := NativeBoundedMap.product S e P G
  let APG := NativeBoundedMap.product S e A PG
  change APG.limit U S e he = _
  rw [← NativeBoundedMap.product_exact U S e he A PG APG (fun _ => rfl),
    ← NativeBoundedMap.product_exact U S e he P G PG (fun _ => rfl)]
  unfold A P G
  rw [nativeBoundedBlock_limit,nativeBoundedBlock_limit,nativeBoundedSymbol_limit,
    ← nativePlateau_component U S e he hp n]

theorem nativePlateauProductBlock_compare (B D : NativeCutBlocks S e) (l n m : ℕ) (z : ℂ) (K : ℝ)
    (hK : ∀ i, ‖(nativePlateauProductBlock S e B D l n m).data i -
      z • (nativePlateauProductBlock S e D B l n m).data i‖ ≤ K) :
    ‖(nativePlateauProductBlock S e B D l n m).limit U S e he -
      z • (nativePlateauProductBlock S e D B l n m).limit U S e he‖ ≤ K := by
  let A := nativePlateauProductBlock S e B D l n m
  let C := (nativePlateauProductBlock S e D B l n m).scale S e z
  let E := NativeBoundedMap.diff S e he A C K hK
  have h := NativeBoundedMap.diff_exact U S e he A C E (fun _ => rfl)
  rw [NativeBoundedMap.scale_limit] at h
  change ‖A.limit U S e he - z • (nativePlateauProductBlock S e D B l n m).limit U S e he‖ ≤ K
  rw [h]
  exact NativeBoundedMap.limit_cost U S e he E

#print axioms XuGap.ActualUltraPreHilbert.nativeBoundedBlock_limit
#print axioms XuGap.ActualUltraPreHilbert.nativeBoundedSymbol_limit
#print axioms XuGap.ActualUltraPreHilbert.NativeBoundedMap.scale_limit
#print axioms XuGap.ActualUltraPreHilbert.nativePlateauProductBlock_limit
#print axioms XuGap.ActualUltraPreHilbert.nativePlateauProductBlock_compare
end ActualUltraPreHilbert
end XuGap
