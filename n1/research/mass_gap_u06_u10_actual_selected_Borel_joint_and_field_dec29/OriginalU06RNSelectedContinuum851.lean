import XuGap.OriginalU06RNClosureLocality851
import XuGap.OriginalU06RNCompactColumnRead851
import XuGap.OriginalU06RNContinuumFromHeat851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
variable {H K ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S:JointSpectrum H} {T:JointSpectrum K}
  (M:ι→OriginalU06HeatFamily851 S) (N:ι→OriginalU06HeatFamily851 T)
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hAdd:∀ (x y:closure (range B)),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hA:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hAdd x y⟩=R x+R y)
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (hD:∀ x y,dist (R x) (R y)≤dist x y)
  (hBand:∀ j,OriginalRNReadEq851 B R (S.resolution.band j) (T.resolution.band j))
  (hRead:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ k,
     OriginalRNReadEq851 B R ((originalU06RNFullRegister851 (M i) f).cols k)
       ((originalU06RNFullRegister851 (N i) f).cols k))
  (parity:ι→Bool) (c:ι→ι)
  (hInv:Function.Involutive c) (hParity:∀ i,parity (c i)=parity i)
  (hAdj:∀ i (t:ℝ),0<t→∀ u v:K,⟪u,(N (c i)).matrix t v⟫_ℂ=
    conj ⟪v,(N i).matrix t u⟫_ℂ)
  (hLoc:∀ i j (f g:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→HasCompactSupport (⇑g:Momentum→ℂ)→
      apart (tsupport f) (tsupport g)→
      (originalU06RNFullRegister851 (M i) f).act*(originalU06RNFullRegister851 (M j) g).act=
      actualRNFieldParityScalar (parity i && parity j)•
        ((originalU06RNFullRegister851 (M j) g).act*(originalU06RNFullRegister851 (M i) f).act))

/-- The actual selected physical continuum sample is assembled from its
same original heat registry and norm-closure correspondence. No
independent selected locality or spectator source is supplied. -/
def originalU06RNSelectedContinuum851:ActualRNContinuumRegister (R:=T.resolution) ι where
  parity:=parity
  conjugate:=c
  involutive:=hInv
  same:=hParity
  point:=fun i=>originalU06RNPointRegister851 (N i)
  forward:=fun i f=>originalU06RNFullRegister851 (N i) f
  back:=fun i f=>originalU06RNFullRegister851 (N (c i)) (originalU06CompactConj851 f)
  dagger:=fun i f j k v u=>originalU06RNFullRegister_dagger851 (N i) f (N (c i)) (hAdj i) j k v u
  pointAdj:=fun i x j k u v=>originalU06RNPointRegister_adjoint851 (N i) (N (c i)) (hAdj i) x j k u v
  sample:=fun i f _ j k u v=>originalU06RNPointRegister_sample851 (N i) f j k u v
  localBand:=by
    intro i j f g hf hg hap k v
    have h:=originalRNClosureLocality851 B R hMul hP hAdd hSmul hA hS hD
      (originalU06RNFullRegister851 (M i) f) (originalU06RNFullRegister851 (M j) g)
      (originalU06RNFullRegister851 (N i) f) (originalU06RNFullRegister851 (N j) g)
      hBand (hRead i f hf) (hRead j g hg)
      (originalU06RNFullSupport851 (M i) f) (originalU06RNFullSupport851 (M j) g)
      (originalU06RNFullSupport851 (N i) f) (originalU06RNFullSupport851 (N j) g)
      (actualRNFieldParityScalar (parity i && parity j)) (hLoc i j f g hf hg hap)
    rw [h,sub_self,LinearMap.zero_apply]

#print axioms originalU06RNSelectedContinuum851
end
end XuGap.NativeSchwartz
