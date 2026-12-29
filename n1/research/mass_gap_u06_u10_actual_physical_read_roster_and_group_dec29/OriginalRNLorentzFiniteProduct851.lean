import XuGap.OriginalRNClosureReadNorm851
import XuGap.ActualCommonRNLorentzFieldEquivariance
namespace XuGap
noncomputable section
open Filter Topology Set Finset
variable {H L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A:LorentzAction S L)

def originalRNLorentzBounded851 (g:L):H→L[ℂ]H:=(A.motion g).W.toLinearIsometry.toContinuousLinearMap

variable (C D:ActualRNFullFieldRegister S.resolution)
def originalRNLorentzProduct851 (g:L) (j n:ℕ):H→L[ℂ]H :=
  ∑ k∈range n,D.cols k*S.resolution.band k*originalRNLorentzBounded851 A g*S.resolution.band j

theorem originalRNLorentzBandFinite851 (g:L) {K:ℝ} (hk:0≤K)
    (hLip:EnergyLipschitz (A.momentum g) K) (j n:ℕ)
    (hn:(1+K)*(1+(j:ℝ))<1+n) (v:H):
    (D.act (A.transform g ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩):H)=
      originalRNLorentzProduct851 A D g j n v:=by
  change (∑' k,D.cols k (S.resolution.band k ((A.motion g).W (S.resolution.band j v))))=_
  rw [tsum_eq_sum (s:=range n)]
  · unfold originalRNLorentzProduct851
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]
    rfl
  · intro k hk'
    have hnk:n≤k:=Nat.le_of_not_gt (fun h=>hk' (mem_range.mpr h))
    have hk'':(1+K)*(1+(j:ℝ))<1+k:=hn.trans_le (add_le_add_left (Nat.cast_le.mpr hnk) 1)
    rw [(A.motion g).outside hk hLip hk'' v,map_zero]

theorem originalRNLorentzCovariantFinite851 (g:L) {K:ℝ} (hk:0≤K)
    (hLip:EnergyLipschitz (A.momentum g) K) (j n:ℕ)
    (hn:(1+K)*(1+(j:ℝ))<1+n)
    (hC:∀ j,C.cols j*S.resolution.band j=C.cols j)
    (hCov:∀ v:S.resolution.smooth,A.transform g (C.act v)=D.act (A.transform g v)):
    originalRNLorentzBounded851 A g*C.cols j=originalRNLorentzProduct851 A D g j n:=by
  ext v
  have hC': C.cols j (S.resolution.band j v)=C.cols j v:=
    congrArg (fun T:H→L[ℂ]H=>T v) (hC j)
  have hh:=congrArg Subtype.val (hCov ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩)
  change (A.motion g).W ((C.act ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩):H)=
    (D.act (A.transform g ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩):H) at hh
  rw [C.onBand,hC',originalRNLorentzBandFinite851 A D g hk hLip j n hn] at hh
  exact hh

#print axioms originalRNLorentzBandFinite851
#print axioms originalRNLorentzCovariantFinite851
end
end XuGap
