import ActualFirstNativeHardQ1Ultra432
import ActualFirstNativeFineEnergyForceUltra432
import ActualFirstNativeHtreeKernelUltra432
import ActualFirstNativeHardPhysicalUltraBase432
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! ActualFirstNativeUncutLocalEnergyCover432 exact physical source -/

/-! One original actual raw hard-fine link/color pays only the original
Wilson fine rows in its true local root cover plus, on the literal
compound crossing, its one actual reference-channel soft noise row.
The local potential is the already proved exact cover construction;
no chosen Hessian floor, fitted source, or volume. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativePathEdit948 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeCompoundReferenceBond432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (e:Link (N*2).val):Link M.val:=
  (actualFirstNativeFinalParent432 N M L cutF cutN e.1,e.2)

def actualFirstNativeUncutEdgeCover432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (F:ActualAuxiliaryForestPaths (N*2).val)(R:ℕ)(q:Link (N*2).val×Fin 3):
    Finset (ActualFirstNativeUncutRow432 N M):=by
  classical
  let S:=actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2
  exact if actualFirstCompoundCrosses432 N L cutN (siteEquiv (N*2) cutF q.1.1) q.1.2 then
    insert (.inr (actualFirstNativeReferenceChannel432,
      actualFirstNativeCompoundReferenceBond432 N M L cutF cutN q.1,q.2)) S
    else S

theorem actualFirstNativeUncutEdgeCoverCard432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (F:ActualAuxiliaryForestPaths (N*2).val)(R:ℕ)(q:Link (N*2).val×Fin 3):
    (actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q).card≤
      (2*R+1)^4*Fintype.card HistTwo+1:=by
  classical
  unfold actualFirstNativeUncutEdgeCover432
  dsimp only
  split
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (actualFirstNativeFineSquareRowsCard432 N M (F.root q.1.1) R q.2) 1)
  · exact (actualFirstNativeFineSquareRowsCard432 N M (F.root q.1.1) R q.2).trans (Nat.le_succ _)

theorem actualFirstNativeUncutEdgeLocalEnergyPrice432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)
    (hRoot:∀x,F.root x=actualFirstNativeHardRoot432 N cutF cutN
      (fineCenter L hL hNM (actualFirstNativeFinalParent432 N M L cutF cutN x)))
    (P Ppatch:ℕ)(hP:2*P<(N*2).val)(hLen:2*L+F.bound+2≤P)
    (hQLen:2*(4*Ppatch+8*Ppatch+2*L)+1≤P)
    (hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(hκ:0<κ)(A:ActualFirstNativePotential432 (N*2).val)
    (hTree:∀x,∀e∈actualRouteReads (F.root x) (F.route x),∀c:Fin 3,A (e,c)=0)
    (q:Link (N*2).val×Fin 3):
    |A q|≤
      (Real.sqrt 384/Real.sqrt κ+
      (2*(F.bound:ℝ)+1+2*(4*((8*Ppatch:ℕ):ℝ)+L))*((12*P+1:ℕ):ℝ)^2)*
        ∑r∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F (12*P+3) q,
          |actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0 r|:=by
  classical
  let E:=actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0
  let root:=F.root q.1.1
  let R:=12*P+3
  let fine:=actualFirstNativeFineSquareRows432 N M root R q.2
  let C:=∑r∈fine,|E r|
  let a:Cochain (N*2).val:=fun e=>A (e,q.2)
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hCap:ActualLocalPrefixSquareCap432 a root (12*P+1) C:=by
    apply actualFirstNativePathSquareCap432
    intro p hp i j
    apply actualFirstNativeFineSquareLocalCap432 N M L J hL hNM cutF cutN S κ A root _
      R (actualFirstNativePathBallMem432 root R p (by dsimp [R];omega)) i j q.2
  let K:ℝ:=Real.sqrt 384/Real.sqrt κ
  have hK:0≤K:=by positivity
  let H:ℝ:=2*(F.bound:ℝ)+1+2*(4*((8*Ppatch:ℕ):ℝ)+L)
  have hH:0≤H:=by positivity
  by_cases hCross:actualFirstCompoundCrosses432 N L cutN (siteEquiv (N*2) cutF q.1.1) q.1.2
  · let b:=actualFirstNativeCompoundReferenceBond432 N M L cutF cutN q.1
    let D:=actualFirstSharedSiteBondRecord432 N M L J (S actualFirstNativeReferenceChannel432) hL hNM b
    have hLroot:root=actualFirstNativeHardRoot432 N cutF cutN D.rootL:=hRoot q.1.1
    have hRroot:F.root (advance q.1.1 q.1.2)=actualFirstNativeHardRoot432 N cutF cutN D.rootR:=by
      rw [hRoot (advance q.1.1 q.1.2),
        actualFirstNativeFinalParentStep432 N M L hNM cutF cutN q.1.1 q.1.2,if_pos hCross]
      rfl
    have hPrice:=actualFirstNativeCrossingTreeColumnCoverPrice432 N cutF cutN hL F a q.1 D hLroot hRroot
      P Ppatch hP hLen hQLen (hPatch actualFirstNativeReferenceChannel432) C hC
      (fun x e he=>hTree x e he q.2) hCap
    let r:ActualFirstNativeUncutRow432 N M:=.inr (actualFirstNativeReferenceChannel432,b,q.2)
    let B:=actualFirstReferenceNativeHardQ1432 N cutF cutN D a
    have hNoise:E r= -(1/Real.sqrt 384*Real.sqrt κ)*B:=by
      change (1/Real.sqrt 384*Real.sqrt κ)*(actualFirstNativeSignedCoarsePotential432 M actualFirstNativeReferenceChannel432 0 (b,q.2)-
        actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S actualFirstNativeReferenceChannel432 A b q.2)=_
      unfold actualFirstNativeSharedLinearQ1432
      dsimp only
      rw [actualFirstNativeReferenceHardPull432 N cutF (cutN+1) A]
      change (1/Real.sqrt 384*Real.sqrt κ)*(actualFirstNativeSignedCoarsePotential432 M actualFirstNativeReferenceChannel432 0 (b,q.2)-
        actualFirstRecordRootedBondLinear432 D (actualFirstNativeHardMidScalar432 N cutF cutN a))=_
      simp [actualFirstNativeSignedCoarsePotential432,actualFirstNativeReferenceChannel432,
        B,actualFirstReferenceNativeHardQ1432] <;> ring
    have hcoef:K*(1/Real.sqrt 384*Real.sqrt κ)=1:=by
      dsimp [K]
      field_simp [Real.sqrt_ne_zero'.mpr hκ,Real.sqrt_ne_zero'.mpr (show 0<(384:ℝ) by norm_num)]
    have hBabs:|B|=K*|E r|:=by
      rw [hNoise,abs_mul,abs_neg,abs_of_nonneg (by positivity :0≤1/Real.sqrt 384*Real.sqrt κ),←mul_assoc,hcoef,one_mul]
    have hFine:∀r'∈fine,r'∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q:=by
      intro r' hr'
      unfold actualFirstNativeUncutEdgeCover432
      rw [if_pos hCross]
      exact Finset.mem_insert_of_mem hr'
    have hSum:C≤∑r'∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q,|E r'|:=
      Finset.sum_le_sum_of_subset_of_nonneg hFine (fun _ _ _=>abs_nonneg _)
    have hr:r∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q:=by
      unfold actualFirstNativeUncutEdgeCover432
      rw [if_pos hCross]
      exact Finset.mem_insert_self _ _
    have hSingle:|E r|≤∑r'∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q,|E r'|:=
      Finset.single_le_sum (f:=fun r=>|E r|) (fun _ _=>abs_nonneg _) hr
    change |A q|≤|B|+H*(((12*P+1:ℕ):ℝ)^2*C) at hPrice
    rw [hBabs] at hPrice
    exact hPrice.trans (by
      calc
        _≤K*(∑r'∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q,|E r'|)+
           H*(((12*P+1:ℕ):ℝ)^2*(∑r'∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q,|E r'|)):=by
             exact add_le_add (mul_le_mul_of_nonneg_left hSingle hK)
               (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum (sq_nonneg _)) hH)
        _=_:=by ring)
  · have hSame:F.root (advance q.1.1 q.1.2)=root:=by
      rw [hRoot (advance q.1.1 q.1.2),
        actualFirstNativeFinalParentStep432 N M L hNM cutF cutN q.1.1 q.1.2,if_neg hCross]
      exact (hRoot q.1.1).symm
    have hp:=actualFirstNativeSameRootTreeColumnCoverPrice432 F a q.1 hSame P hP (by omega)
      C hC (fun x e he=>hTree x e he q.2) hCap
    change |A q|≤(2*(F.bound:ℝ)+1)*(((12*P+1:ℕ):ℝ)^2*C) at hp
    have hcv:actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q=fine:=by
      unfold actualFirstNativeUncutEdgeCover432
      rw [if_neg hCross]
    change |A q|≤(K+H*((12*P+1:ℕ):ℝ)^2)*∑r'∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q,|E r'|
    rw [hcv]
    change |A q|≤(K+H*((12*P+1:ℕ):ℝ)^2)*C
    have hEx:0≤(2:ℝ)*(4*((8*Ppatch:ℕ):ℝ)+L):=by positivity
    have hc:(2*(F.bound:ℝ)+1)*((12*P+1:ℕ):ℝ)^2≤K+H*((12*P+1:ℕ):ℝ)^2:=by
      calc
        _≤H*((12*P+1:ℕ):ℝ)^2:=mul_le_mul_of_nonneg_right (by dsimp [H];linarith) (sq_nonneg _)
        _≤_:=by linarith
    apply hp.trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hC

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutEdgeLocalEnergyPrice432

/-! ActualFirstNativeUncutEdgeCoverHit432 exact physical source -/

/-! Complete actual local edge energy support incidence, before
period. Fine Wilson rows use actual chosen-root cover hits. Each
reference noise row is hit only by raw links whose literal compound
parent is its stored coarse base; their actual generated tree root
is the same physical hard odd root and actual routes have length
F.bound. No arbitrary row amplification or period factor. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
local instance (p:Prop) : Decidable p := Classical.propDecidable p
variable (N M:ℕ+)(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstNativeUncutEdgeCoverHit432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (F:ActualAuxiliaryForestPaths (N*2).val)
    (hRoot:∀x,F.root x=actualFirstNativeHardRoot432 N cutF cutN
      (fineCenter L hL hNM (actualFirstNativeFinalParent432 N M L cutF cutN x)))
    (R:ℕ)(r:ActualFirstNativeUncutRow432 N M):
    (Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
      r∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q)).card≤
      4*(2*(4*R+F.bound)+1)^4:=by
  classical
  cases r with
  | inl r=>
    have hs:(Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
      Sum.inl r∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q))⊆
      (Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
        Sum.inl r∈actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2)):=by
      intro q hq
      have h:Sum.inl r∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q:=(Finset.mem_filter.mp hq).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      unfold actualFirstNativeUncutEdgeCover432 at h
      dsimp only at h
      split at h
      · rcases Finset.mem_insert.mp h with he|he
        · cases he
        · exact he
      · exact h
    exact (Finset.card_le_card hs).trans (actualFirstNativeFineSquareRowHit432 N M F R (.inl r))
  | inr r=>
    let root:=actualFirstNativeHardRoot432 N cutF cutN (fineCenter L hL hNM r.2.1.1)
    let T:=((actualFirstNativePathBall432 root F.bound).product (Finset.univ:Finset (Fin 4))).product {r.2.2}
    have hs:(Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
      Sum.inr r∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q))⊆T:=by
      intro q hq
      have h:Sum.inr r∈actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R q:=(Finset.mem_filter.mp hq).2
      have hNo:¬Sum.inr r∈actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2:=by
        intro hh
        obtain ⟨v,hv,hvEq⟩:=Finset.mem_image.mp hh
        cases hvEq
      unfold actualFirstNativeUncutEdgeCover432 at h
      dsimp only at h
      split at h
      · rcases Finset.mem_insert.mp h with he|he
        · have hh:=Sum.inr.inj he
          have hcol:r.2.2=q.2:=congrArg (fun t:ActualFirstSignedChannel432×Link M.val×Fin 3=>t.2.2) hh
          have hb:r.2.1.1=actualFirstNativeFinalParent432 N M L cutF cutN q.1.1:=
            congrArg (fun t:ActualFirstSignedChannel432×Link M.val×Fin 3=>t.2.1.1) hh
          have hroot:F.root q.1.1=root:=by rw [hRoot q.1.1,←hb]
          apply Finset.mem_product.mpr
          refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,Finset.mem_singleton.mpr hcol.symm⟩
          have hp:=actualFirstNativePathBallMem432 (F.root q.1.1) F.bound (F.route q.1.1) (F.length_bound q.1.1)
          rw [F.endpoint,hroot] at hp
          exact hp
        · exact (hNo he).elim
      · exact (hNo h).elim
    calc
      _≤T.card:=Finset.card_le_card hs
      _=4*(actualFirstNativePathBall432 root F.bound).card:=by
        let V:=actualFirstNativePathBall432 root F.bound
        have h1:(V.product (Finset.univ:Finset (Fin 4))).card=V.card*4:=by
          exact (Finset.card_product V (Finset.univ:Finset (Fin 4))).trans (by simp)
        have h2:T.card=(V.product (Finset.univ:Finset (Fin 4))).card:=by
          exact (Finset.card_product (V.product (Finset.univ:Finset (Fin 4))) ({r.2.2}:Finset (Fin 3))).trans (by simp)
        rw [h2,h1]
        change V.card*4=4*V.card
        omega
      _≤4*(2*F.bound+1)^4:=Nat.mul_le_mul_left _ (actualFirstNativePathBallCard432 root F.bound)
      _≤_:=by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by omega) 4

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutEdgeCoverHit432

/-! ActualFirstNativeUncutEnergySum432 exact physical source -/

/-! Finite summation of the actual first hard-fine stored edge price
into the literal uncut Wilson/noise row energy. The physical read-set
cardinality and each actual row hit count are explicit suppliers,
not a selected Hessian floor or a volume normalization. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
local instance (p:Prop) : Decidable p := Classical.propDecidable p
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeUncutEnergySum432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)
    (cover:Link (N*2).val×Fin 3→Finset (ActualFirstNativeUncutRow432 N M))
    (K:ℝ)(hK:0≤K)(Rcap Hit:ℕ)
    (hRow:∀q,(cover q).card≤Rcap)
    (hHit:∀r,(Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>r∈cover q)).card≤Hit)
    (hPrice:∀q,|A q|≤K*∑r∈cover q,|actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0 r|):
    (∑q:Link (N*2).val×Fin 3,(A q)^2)≤
      K^2*(Rcap:ℝ)*Hit*(∑r,(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0 r)^2):=by
  classical
  let E:=actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0
  have hq(q:Link (N*2).val×Fin 3):
      (A q)^2≤K^2*(Rcap:ℝ)*(∑r∈cover q,(E r)^2):=by
    have ha:(A q)^2≤(K*∑r∈cover q,|E r|)^2:=by
      rw [←sq_abs (A q)]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (Finset.sum_nonneg (fun _ _=>abs_nonneg _)))).2 (hPrice q)
    have hb:=Finset.sum_mul_sq_le_sq_mul_sq (cover q) (fun _ : ActualFirstNativeUncutRow432 N M=>(1:ℝ)) (fun r=>|E r|)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs] at hb
    calc
      _≤_:=ha
      _=K^2*(∑r∈cover q,|E r|)^2:=by ring
      _≤K^2*((cover q).card:ℝ)*(∑r∈cover q,(E r)^2):=by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (sq_nonneg K)
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hRow q) (sq_nonneg K)
  have hSwap:
      (∑q:Link (N*2).val×Fin 3,∑r∈cover q,(E r)^2)=
      ∑r:ActualFirstNativeUncutRow432 N M,
        ((Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>r∈cover q)).card:ℝ)*(E r)^2:=by
    calc
      _=∑q:Link (N*2).val×Fin 3,∑r:ActualFirstNativeUncutRow432 N M,
        if r∈cover q then (E r)^2 else 0:=by
          apply Finset.sum_congr rfl
          intro q _
          rw [←Finset.sum_filter]
          simp
      _=∑r:ActualFirstNativeUncutRow432 N M,∑q:Link (N*2).val×Fin 3,
        if r∈cover q then (E r)^2 else 0:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro r _
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hMass:(∑q:Link (N*2).val×Fin 3,∑r∈cover q,(E r)^2)≤(Hit:ℝ)*∑r,(E r)^2:=by
    rw [hSwap,Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _=>mul_le_mul_of_nonneg_right (by exact_mod_cast hHit r) (sq_nonneg _))
  calc
    _≤∑q:Link (N*2).val×Fin 3,K^2*(Rcap:ℝ)*(∑r∈cover q,(E r)^2):=
      Finset.sum_le_sum (fun q _=>hq q)
    _=K^2*(Rcap:ℝ)*(∑q:Link (N*2).val×Fin 3,∑r∈cover q,(E r)^2):=by rw [Finset.mul_sum]
    _≤K^2*(Rcap:ℝ)*((Hit:ℝ)*∑r,(E r)^2):=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg (sq_nonneg K) (by positivity))
    _=_:=by dsimp only [E];ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutEnergySum432

/-! ActualFirstNativeUncutUniformEnergyFloor432 exact physical source -/

/-! Exact actual first physical uncut tree-slice quadratic energy
floor, independent of the fine/output period. Includes the same
original positive Wilson row and all signed soft noise rows. All
suppliers are eventual true geometric registration: bounded actual
permitted forest routes, compound-parent roots, protected lift box,
and zero on actual chosen tree reads. No inverse/floor assumption. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
local instance (p:Prop) : Decidable p := Classical.propDecidable p
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeFloorRadius432(L Ppatch Btree:ℕ):ℕ:=
  2*L+Btree+2+2*(4*Ppatch+8*Ppatch+2*L)+1

def actualFirstNativeFloorPrice432(L Ppatch Btree:ℕ)(κ:ℝ):ℝ:=
  let P:=actualFirstNativeFloorRadius432 L Ppatch Btree
  Real.sqrt 384/Real.sqrt κ+
    (2*(Btree:ℝ)+1+2*(4*((8*Ppatch:ℕ):ℝ)+L))*((12*P+1:ℕ):ℝ)^2

def actualFirstNativeFloorRowCap432(L Ppatch Btree:ℕ):ℕ:=
  let R:=12*actualFirstNativeFloorRadius432 L Ppatch Btree+3
  (2*R+1)^4*Fintype.card HistTwo+1

def actualFirstNativeFloorHitCap432(L Ppatch Btree:ℕ):ℕ:=
  let R:=12*actualFirstNativeFloorRadius432 L Ppatch Btree+3
  4*(2*(4*R+Btree)+1)^4

theorem actualFirstNativeUncutUniformEnergyFloor432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)
    (Ppatch Btree:ℕ)
    (hPeriod:2*actualFirstNativeFloorRadius432 L Ppatch Btree<(N*2).val)
    (hTreeBound:F.bound≤Btree)
    (hRoot:∀x,F.root x=actualFirstNativeHardRoot432 N cutF cutN
      (fineCenter L hL hNM (actualFirstNativeFinalParent432 N M L cutF cutN x)))
    (hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(hκ:0<κ)(A:ActualFirstNativePotential432 (N*2).val)
    (hTree:∀x,∀e∈actualRouteReads (F.root x) (F.route x),∀c:Fin 3,A (e,c)=0):
    (∑q:Link (N*2).val×Fin 3,(A q)^2)≤
       (actualFirstNativeFloorPrice432 L Ppatch Btree κ)^2*
       (actualFirstNativeFloorRowCap432 L Ppatch Btree:ℝ)*
       (actualFirstNativeFloorHitCap432 L Ppatch Btree:ℝ)*
       (∑r,(actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0 r)^2):=by
  classical
  let P:=actualFirstNativeFloorRadius432 L Ppatch Btree
  let R:=12*P+3
  let K:=actualFirstNativeFloorPrice432 L Ppatch Btree κ
  have hK:0≤K:=by dsimp [K,actualFirstNativeFloorPrice432];positivity
  let cover:=actualFirstNativeUncutEdgeCover432 N M L cutF cutN F R
  have hRow:∀q,(cover q).card≤actualFirstNativeFloorRowCap432 L Ppatch Btree:=
    actualFirstNativeUncutEdgeCoverCard432 N M L cutF cutN F R
  have hHit:∀r,(Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>r∈cover q)).card≤
      actualFirstNativeFloorHitCap432 L Ppatch Btree:=by
    intro r
    apply (actualFirstNativeUncutEdgeCoverHit432 N M L hL hNM cutF cutN F hRoot R r).trans
    unfold actualFirstNativeFloorHitCap432
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by dsimp [R]; omega) 4
  have hLen:2*L+F.bound+2≤P:=by dsimp [P,actualFirstNativeFloorRadius432];omega
  have hQLen:2*(4*Ppatch+8*Ppatch+2*L)+1≤P:=by dsimp [P,actualFirstNativeFloorRadius432];omega
  have hPrice:∀q,|A q|≤K*∑r∈cover q,
      |actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0 r|:=by
    intro q
    apply (actualFirstNativeUncutEdgeLocalEnergyPrice432 N M L J hL hNM cutF cutN S F hRoot
      P Ppatch hPeriod hLen hQLen hPatch κ hκ A hTree q).trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>abs_nonneg _))
    dsimp [K,actualFirstNativeFloorPrice432]
    have hB:(F.bound:ℝ)≤Btree:=by exact_mod_cast hTreeBound
    have hc:2*(F.bound:ℝ)+1+2*(4*((8*Ppatch:ℕ):ℝ)+L)≤2*(Btree:ℝ)+1+2*(4*((8*Ppatch:ℕ):ℝ)+L):=by linarith
    exact add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg (((12*P+1:ℕ):ℝ)))) _
  exact actualFirstNativeUncutEnergySum432 N M L J hL hNM cutF cutN S κ A cover K hK
    (actualFirstNativeFloorRowCap432 L Ppatch Btree) (actualFirstNativeFloorHitCap432 L Ppatch Btree)
    hRow hHit hPrice

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutUniformEnergyFloor432
