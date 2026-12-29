import XuGap.ActualCommonRNLocalityClosure
import XuGap.ContinuumSector
noncomputable section
open Filter Topology Finset
namespace XuGap
variable {H L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A:LorentzAction S L)

/-- The actual Lorentz action on the literal common rapid domain. -/
def actualRNLorentzCore (g:L):Module.End ℂ S.resolution.smooth where
  toFun:=A.transform g
  map_add' u v:=by apply Subtype.ext; exact map_add (A.motion g).W (u:H) (v:H)
  map_smul' c v:=by apply Subtype.ext; exact map_smul (A.motion g).W c (v:H)

/-- The same spectral motion gives a quantitative graph seminorm bound,
so original finite-input Lorentz field relations extend on the same D. -/
theorem actualRNLorentzCore_graphBound (g:L) {K:ℝ} (hk:0≤K) (h:EnergyLipschitz (A.momentum g) K)
    (r:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p r (actualRNLorentzCore A g v)≤(2*(1+K)^r)*S.resolution.pieces.p (r+2) v:=by
  apply S.resolution.pieces.least
  intro j
  change (1+(j:ℝ))^r*‖S.resolution.band j ((A.motion g).W v)‖≤_
  have ht:=(S.resolution.band j).continuous.continuousAt.tendsto.comp
    ((A.motion g).W.continuous.continuousAt.tendsto.comp (S.resolution.exhaustive v))
  apply le_of_tendsto (ht.norm.const_mul ((1+(j:ℝ))^r))
  filter_upwards with n
  simp only [Function.comp_apply,map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :0≤(1+(j:ℝ))^r)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k _=>(A.motion g).weight hk h v r j k)).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (S.resolution.pieces.weight_sum r n v) (by positivity)).trans_eq (by ring)

#print axioms XuGap.actualRNLorentzCore
#print axioms XuGap.actualRNLorentzCore_graphBound
end XuGap
