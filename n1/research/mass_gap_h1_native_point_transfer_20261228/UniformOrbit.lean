import D4Bridge.DiagonalSpan
import D4Bridge.SpinTables

/-! A different list for each diagonal matrix element suffices. The original smooth domain supplies the Baire space. Each transformed label has its own energy order. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
theorem orbit_uniform (h : ∀ g v, ∃ w, C.contravariant g v w)
    (poly : diagonalOrbits C B) : scalarOrbits C B := by
  intro v
  choose f hf using fun g => h g v
  let P (g : Λ) :=
    (Z.fields.form (C.label false (f g))).read 0 +
    (Z.fields.form (C.label true (f g))).read 0
  have eq (g : Λ) (a b : J.resolution.smooth) :
      C.point v (Z.action.transform g⁻¹ a) (Z.action.transform g⁻¹ b) = P g a b := by
    rw [hf g,Z.action.transform_inv,Z.action.transform_inv]
    rfl
  let R := J.resolution
  let q : smoothGraph R → Λ → ℂ := fun x g => P g (graphRead R x) (graphRead R x)
  have cont : Continuous q := by
    refine continuous_pi fun g => ?_
    exact ((graph_form R (Z.fields.form (C.label false (f g))) 0).add
      (graph_form R (Z.fields.form (C.label true (f g))) 0)).comp
        (continuous_id.prodMk continuous_id)
  letI := graph_baire R
  obtain ⟨w,hw⟩ := quadratic_cover (fun w => LinearMap.range (orbitTable B w))
    (orbit_closed B) q cont (by
      intro x a t
      funext g
      simp only [q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add (graphRead R),
        map_sub (graphRead R), map_smul (graphRead R)]
      exact diagonal_translate (P g) (graphRead R x) (graphRead R a) t) (by
      intro x
      obtain ⟨n,u,c,hc⟩ := poly v (graphRead R x)
      exact ⟨⟨n,u⟩,c,funext fun g => (hc g).symm.trans (eq g _ _)⟩)
  have diag (a : J.resolution.smooth) : (fun g => P g a a) ∈
      LinearMap.range (orbitTable B w) := by
    obtain ⟨x,rfl⟩ := graph_surjective R a
    exact hw x
  refine ⟨w.1,w.2,fun a b => ?_⟩
  obtain ⟨c,hc⟩ := diagonal_polarize P _ diag a b
  exact ⟨c,fun g => (eq g a b).trans (congrFun hc g).symm⟩

theorem orbit_diagonal (h : scalarOrbits C B) : diagonalOrbits C B := by
  intro v a
  obtain ⟨n,w,t⟩ := h v
  exact ⟨n,w,t a a⟩

#print axioms XuGap.NativeSchwartz.orbit_uniform
#print axioms XuGap.NativeSchwartz.orbit_diagonal
end XuGap.NativeSchwartz
