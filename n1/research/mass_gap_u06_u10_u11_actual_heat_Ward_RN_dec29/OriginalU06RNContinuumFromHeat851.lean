import XuGap.OriginalU06RNPointRegister851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
variable {H V ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] {S:JointSpectrum H}
 (L:V→ₗ[ℂ]S.resolution.smooth)
 (hDense:OriginalWordGraphDense851 S (LinearMap.range L))
 (M:ι→OriginalU06HeatFamily851 S) (parity:ι→Bool) (c:ι→ι)
 (hInv:Function.Involutive c) (hParity:∀ i,parity (c i)=parity i)
 (hAdj:∀ i (t:ℝ),0<t→∀ u v:H,⟪u,(M (c i)).matrix t v⟫_ℂ=
    conj ⟪v,(M i).matrix t u⟫_ℂ)

def originalU06RNContinuumFromHeat851
   (hLoc:∀ i j (f g:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→HasCompactSupport (⇑g:Momentum→ℂ)→
      apart (tsupport f) (tsupport g)→∀ u v:V,
      ⟪(originalU06ActualSmear851 (M i) f (originalU06ActualSmear851 (M j) g (L u)):H),(L v:H)⟫_ℂ=
      if parity i && parity j then
        -⟪(originalU06ActualSmear851 (M j) g (originalU06ActualSmear851 (M i) f (L u)):H),(L v:H)⟫_ℂ
      else
        ⟪(originalU06ActualSmear851 (M j) g (originalU06ActualSmear851 (M i) f (L u)):H),(L v:H)⟫_ℂ):
    ActualRNContinuumRegister (R:=S.resolution) ι where
  parity:=parity
  conjugate:=c
  involutive:=hInv
  same:=hParity
  point:=fun i=>originalU06RNPointRegister851 (M i)
  forward:=fun i f=>originalU06RNFullRegister851 (M i) f
  back:=fun i f=>originalU06RNFullRegister851 (M (c i)) (originalU06CompactConj851 f)
  dagger:=fun i f j k v u=>originalU06RNFullRegister_dagger851 (M i) f (M (c i)) (hAdj i) j k v u
  pointAdj:=fun i x j k u v=>originalU06RNPointRegister_adjoint851 (M i) (M (c i)) (hAdj i) x j k u v
  sample:=fun i f _ j k u v=>originalU06RNPointRegister_sample851 (M i) f j k u v
  localBand:=by
    intro i j f g hf hg hap k v
    simp only [originalU06RNFullRegister_act851]
    have h:=originalU06ActualLocality851 L hDense (M i) (M j) f g (parity i) (parity j)
      (hLoc i j f g hf hg hap)
    rw [h]
    cases hp:parity i && parity j <;> simp [actualRNFieldParityScalar,hp]

#print axioms originalU06RNContinuumFromHeat851
end
end XuGap.NativeSchwartz
