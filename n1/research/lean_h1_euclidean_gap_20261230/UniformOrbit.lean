import LineClustering

/-!
# A countable approximation uniform in the translation variable
-/
noncomputable section
open TopologicalSpace Set
open scoped InnerProductSpace
namespace XuGap
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

theorem JointSpectrum.entry_dist (S : JointSpectrum H) (v w v' w' : H) (x : FourMomentum) :
    dist ⟪v,S.U x w⟫_ℂ ⟪v',S.U x w'⟫_ℂ ≤ dist v v' * ‖w‖ + ‖v'‖ * dist w w' := by
  refine (dist_triangle _ ⟪v',S.U x w⟫_ℂ _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm,dist_eq_norm,← inner_sub_left,← S.unitary x w]
    exact norm_inner_le_norm _ _
  · rw [dist_eq_norm,dist_eq_norm,← inner_sub_right,← map_sub,← S.unitary x (w-w')]
    exact norm_inner_le_norm _ _

theorem LorentzAction.countable_approx [SeparableSpace L] (A : LorentzAction S L)
    (v w : H) (g : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ x, dist ⟪(A.motion g).W v, S.U x ((A.motion g).W w)⟫_ℂ
       ⟪(A.motion (denseSeq L i)).W v, S.U x ((A.motion (denseSeq L i)).W w)⟫_ℂ ≤ ε := by
  let f (a : L) := dist ((A.motion g).W v) ((A.motion a).W v) * ‖w‖ +
    ‖v‖ * dist ((A.motion g).W w) ((A.motion a).W w)
  have c : Continuous f :=
    ((continuous_const.dist (A.continuous v)).mul continuous_const).add
      (continuous_const.mul (continuous_const.dist (A.continuous w)))
  obtain ⟨i,hi⟩ := (denseRange_denseSeq L).exists_mem_open
    (isOpen_lt c (continuous_const (y := ε))) ⟨g,by simpa [f] using hε⟩
  refine ⟨i,fun x => (S.entry_dist _ _ _ _ x).trans ?_⟩
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact le_of_lt hi

#print axioms XuGap.JointSpectrum.entry_dist
#print axioms XuGap.LorentzAction.countable_approx
end XuGap
