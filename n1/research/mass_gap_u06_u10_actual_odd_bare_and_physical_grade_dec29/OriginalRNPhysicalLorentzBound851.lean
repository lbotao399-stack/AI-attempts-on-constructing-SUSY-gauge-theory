import XuGap.OriginalRNSelectedLorentzLimit851
namespace XuGap
noncomputable section
open Filter Topology
theorem originalRNLorentzNormLipschitz851 (G:FourMomentum→L[ℝ]FourMomentum) (K:ℝ)
 (hG:‖G‖≤K):EnergyLipschitz G K:=by
  intro p hp
  have h0:0≤p.1:=(norm_nonneg _).trans hp
  have hn:‖p‖=p.1:=by
    change max ‖p.1‖ ‖p.2‖=p.1
    rw [Real.norm_eq_abs,abs_of_nonneg h0,max_eq_left hp]
  have h1: |(G p).1|≤‖G p‖:=by simpa only [Real.norm_eq_abs] using norm_fst_le (G p)
  exact (le_abs_self _).trans (h1.trans ((G.le_of_opNorm_le hG p).trans_eq (by rw [hn])))
#print axioms originalRNLorentzNormLipschitz851
end
end XuGap
