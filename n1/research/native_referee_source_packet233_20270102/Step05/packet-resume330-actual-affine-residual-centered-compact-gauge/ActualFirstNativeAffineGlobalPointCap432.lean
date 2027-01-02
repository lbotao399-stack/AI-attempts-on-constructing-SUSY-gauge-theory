import ActualFirstNativeGeneratedAffineForce432
import ActualFirstNativeSignedNoiseReadSupport432

/-! Uniform before-period global pointwise cap of the literal local
raw/coarse affine fields zero-extended outside the actual cover. Full
actual signed noise and positive Wilson E1 cap uses true original
Q1 support bound, not an arbitrary f-row fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualFirstNativeAffineTensorCap432(b:Fin 3→Fin 4→Fin 4→ℝ):ℝ:=∑c:Fin 3,∑i:Fin 4,∑j:Fin 4,|b c i j|

theorem actualFirstNativeAffineTensorCapNonneg432(b:Fin 3→Fin 4→Fin 4→ℝ):0≤actualFirstNativeAffineTensorCap432 b:=by unfold actualFirstNativeAffineTensorCap432;positivity

theorem actualFirstNativeAffineTensorPointCap432(b:Fin 3→Fin 4→Fin 4→ℝ)(c:Fin 3)(i j:Fin 4):
    |b c i j|≤actualFirstNativeAffineTensorCap432 b:=by
  unfold actualFirstNativeAffineTensorCap432
  calc
    |b c i j|≤∑k:Fin 4,|b c i k|:=Finset.single_le_sum (f:=fun k:Fin 4=>|b c i k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    _≤∑l:Fin 4,∑k:Fin 4,|b c l k|:=Finset.single_le_sum (f:=fun l:Fin 4=>∑k:Fin 4,|b c l k|) (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)) (Finset.mem_univ i)
    _≤∑v:Fin 3,∑l:Fin 4,∑k:Fin 4,|b v l k|:=Finset.single_le_sum (f:=fun v:Fin 3=>∑l:Fin 4,∑k:Fin 4,|b v l k|) (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))) (Finset.mem_univ c)

theorem actualFirstNativeLocalAffineGlobalCap432(P:ℕ)(root:Site n)(b:Fin 3→Fin 4→Fin 4→ℝ)(s:ℝ)
    (e:Link n)(c:Fin 3):
    |actualFirstNativeLocalAffine432 P root (b c) s e|≤2*|s| *(P:ℝ)*actualFirstNativeAffineTensorCap432 b:=by
  classical
  unfold actualFirstNativeLocalAffine432
  split_ifs with h
  · let d:=Classical.choose h
    have hd:∀j,|d j|≤(P:ℤ):=(Classical.choose_spec h).1
    change |firstLiftedAffine432 (b c) s d e.2|≤_
    unfold firstLiftedAffine432
    rw [abs_mul]
    have hsum:|∑j:Fin 4,(d j:ℝ)*b c j e.2|≤4*(P:ℝ)*actualFirstNativeAffineTensorCap432 b:=by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _≤∑j:Fin 4,(P:ℝ)*actualFirstNativeAffineTensorCap432 b:=by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (by exact_mod_cast hd j) (actualFirstNativeAffineTensorPointCap432 b c j e.2) (abs_nonneg _) (by positivity)
        _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    rw [abs_div,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    nlinarith only [mul_le_mul_of_nonneg_left hsum (abs_nonneg s)]
  · simp only [abs_zero]
    have hb:=actualFirstNativeAffineTensorCapNonneg432 b
    positivity
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeLocalAffineGlobalCap432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeAffineRawPrice432(L P:ℕ)(b:Fin 3→Fin 4→Fin 4→ℝ):ℝ:=
    2*|1/(2*(L:ℝ))^2| *(P:ℝ)*actualFirstNativeAffineTensorCap432 b

def actualFirstNativeAffineCoarsePrice432(P:ℕ)(b:Fin 3→Fin 4→Fin 4→ℝ):ℝ:=
    2*(P:ℝ)*actualFirstNativeAffineTensorCap432 b

def actualFirstNativeAffineE1Price432(L Ppatch Praw Pcoarse:ℕ)(κ:ℝ)(b:Fin 3→Fin 4→Fin 4→ℝ):ℝ:=
    4*actualFirstNativeAffineRawPrice432 L Praw b+
      (1/Real.sqrt 384)*Real.sqrt κ*(actualFirstNativeAffineCoarsePrice432 Pcoarse b+
        (4*((8*Ppatch:ℕ):ℝ)+(L:ℝ))*(2*actualFirstNativeAffineRawPrice432 L Praw b))

theorem actualFirstNativeAffineE1GlobalCap432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (Ppatch Praw Pcoarse:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(b:Fin 3→Fin 4→Fin 4→ℝ)(r:ActualFirstNativeUncutRow432 N M):
    |actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
      (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
      (actualFirstNativeCoarseAffineField432 M Pcoarse b) r|≤actualFirstNativeAffineE1Price432 L Ppatch Praw Pcoarse κ b:=by
  let A:=actualFirstNativeRawAffineField432 N cutF cutN L Praw b
  let B:=actualFirstNativeCoarseAffineField432 M Pcoarse b
  let a:=actualFirstNativeAffineRawPrice432 L Praw b
  let c:=actualFirstNativeAffineCoarsePrice432 Pcoarse b
  have hb:=actualFirstNativeAffineTensorCapNonneg432 b
  have ha:0≤a:=by unfold a actualFirstNativeAffineRawPrice432;positivity
  have hc:0≤c:=by unfold c actualFirstNativeAffineCoarsePrice432;positivity
  have hA(q:Link (N*2).val)(c0:Fin 3):|A (q,c0)|≤a:=by
    change |actualFirstNativeLocalAffine432 Praw _ (b c0) (1/(2*(L:ℝ))^2) q|≤_
    exact actualFirstNativeLocalAffineGlobalCap432 Praw _ b _ q c0
  have hB(q:Link M.val)(c0:Fin 3):|B (q,c0)|≤c:=by
    change |actualFirstNativeLocalAffine432 Pcoarse _ (b c0) 1 q|≤_
    have h:=actualFirstNativeLocalAffineGlobalCap432 Pcoarse (rawTopNativePeriodizeLiftSite432 (n:=M.val) 0) b 1 q c0
    simpa [c,actualFirstNativeAffineCoarsePrice432] using h
  rcases r with p|p
  · let x:=p.1.1
    let i:=orderedFaceAxis p.1.2 0
    let j:=orderedFaceAxis p.1.2 1
    let k:=p.2
    change |A ((x,i),k)+A ((advance x i,j),k)-A ((advance x j,i),k)-A ((x,j),k)|≤_
    have h1:=abs_sub (A ((x,i),k)+A ((advance x i,j),k)-A ((advance x j,i),k)) (A ((x,j),k))
    have h2:=abs_sub (A ((x,i),k)+A ((advance x i,j),k)) (A ((advance x j,i),k))
    have h3:=abs_add_le (A ((x,i),k)) (A ((advance x i,j),k))
    have hA':|A ((x,i),k)+A ((advance x i,j),k)-A ((advance x j,i),k)-A ((x,j),k)|≤4*a:=by
      linarith [hA (x,i) k,hA (advance x i,j) k,hA (advance x j,i) k,hA (x,j) k]
    refine hA'.trans ?_
    unfold actualFirstNativeAffineE1Price432
    apply le_add_of_nonneg_right
    positivity
  · let h:=p.1
    let e:=p.2.1
    let col:=p.2.2
    let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
    obtain ⟨_,hPL⟩:=actualFirstNativeProtectedLiftLength432 N D Ppatch (hPatch h)
    have hQ:=actualFirstNativeSignedQ1LocalReadBound432 N M L J hL hNM cutF cutN S h e col A (8*Ppatch) a ha hPL (fun q _=>hA q col)
    have hC:|actualFirstNativeSignedCoarsePotential432 M h B (e,col)|≤c:=by
      unfold actualFirstNativeSignedCoarsePotential432
      split_ifs <;> simpa using hB (actualOldNativeSignedPhysicalStored432 h e) col
    change |(1/Real.sqrt 384)*Real.sqrt κ*(actualFirstNativeSignedCoarsePotential432 M h B (e,col)-actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e col)|≤_
    rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(1/Real.sqrt 384)*Real.sqrt κ)]
    have h:= (abs_sub _ _).trans (add_le_add hC hQ)
    refine (mul_le_mul_of_nonneg_left h (by positivity:(0:ℝ)≤(1/Real.sqrt 384)*Real.sqrt κ)).trans ?_
    unfold actualFirstNativeAffineE1Price432
    exact le_add_of_nonneg_left (by positivity)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAffineE1GlobalCap432
