import OrbitLadder
import YM.CF.Scree.Locus
/-! # The contracted complex measure cannot gain total variation in a forest step -/
/-! # The native forest average with an arbitrary vector in the fine slot -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (v : Orbit (mid b B) → Phys (mid b B))

variable (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
variable (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
    JointB G (seine G F q d Z (A s),A s) e)
variable (he : e ≤ δ) (hd : 0 < δ) (hp : T.IsKernel β SU.group)

def orbitNorm {n : Side} (w : OrbitVector n) := ∫ u, ‖beamZ n (w u)‖ ∂city n

theorem orbitNorm_value {n : Side} (w : OrbitVector n) :
    ‖orbitValue w‖ ≤ orbitNorm w := norm_integral_le_integral_norm _

include h k g he hd in
theorem forest_conditional (s : Orbit (mid a B)) (u : Orbit (mid b B)) :
    beamZ _ (forestTransfer G T A D q d Q β M v j s u) =
      T.density β u.1 s.1 • beamZ _ (v u) := by
  letI : Nonempty (Forest (ratio G)) := Tree.select _ (show Odd G.count.val from h.symm ▸ o)
  refine transfer_contraction P G T β M Q
    (fun F s u => (seine G F q d (D u) (A s),A s)) v h k ?_ hd s u
  intro F s u
  have p := g F (D u) s
  exact ⟨p.fg.shrink he,p.cg.shrink he,fun x => (p.follow x).trans he⟩

include h k g he hd hp
theorem forest_conditional_norm (u : Orbit (mid b B)) :
    (∫ s, ‖beamZ _ (forestTransfer G T A D q d Q β M v j s u)‖ ∂city (mid a B)) =
      ‖beamZ _ (v u)‖ := by
  simp_rw [forest_conditional P G T A D q d Q β M v h k g he hd,
    norm_smul,Real.norm_of_nonneg (hp.positive _ _)]
  rw [integral_mul_const,city,integral_prod]
  · simp only [integral_const,probReal_univ,one_smul,hp.total,one_mul]
  exact (hp.integrable u.1).comp_fst _

theorem forest_norm_le
    (hf : Integrable (fun z : Orbit (mid a B) × Orbit (mid b B) =>
      forestTransfer G T A D q d Q β M v j z.1 z.2)
      ((city (mid a B)).prod (city (mid b B)))) :
    orbitNorm (fun s => ∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B)) ≤
      orbitNorm v := by
  let K := contraction (mid a B)
  have hK := K.integrable_comp hf
  refine le_trans (b := ∫ s, (∫ u, ‖beamZ _ (forestTransfer G T A D q d Q β M v j s u)‖
    ∂city (mid b B)) ∂city (mid a B)) ?_ ?_
  · refine integral_mono_ae (K.integrable_comp hf.integral_prod_left).norm
      hK.norm.integral_prod_left ?_
    filter_upwards [hf.prod_right_ae] with s hs
    change ‖K (∫ u, forestTransfer G T A D q d Q β M v j s u ∂city (mid b B))‖ ≤ _
    rw [← K.integral_comp_comm hs]
    exact norm_integral_le_integral_norm _
  · refine le_of_eq ((integral_prod _ hK.norm).symm.trans ((integral_prod_symm _ hK.norm).trans ?_))
    exact integral_congr_ae (Filter.Eventually.of_forall
      (forest_conditional_norm P G T A D q d Q β M v h k g he hd hp))

end
end Paper.Occupied
