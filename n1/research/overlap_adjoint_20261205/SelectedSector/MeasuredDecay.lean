import SelectedSector.SurfaceChange
import SelectedSector.Detect

/-! On a fixed finite output space, a positive power error against
each separated probe implies a positive power error in damped operator
norm uniformly on every integer cut. The observations can have a
common kernel in coefficient space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F) {I : Type} (p : Separated I V)
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (f : D →ₗ[ℂ] V) (z : ℝ → D)

theorem measured_decay (h : ∀ i, PowerError (fun t => p.eval i (f (z t)))) :
    CutRemainder C (fun _ _ => 0) (fun t => f (z t)) := by
  obtain ⟨a⟩ := interpolation_exists (fun i => (p.eval i).comp f)
  let v := fun t j => p.eval (a.pick j) (f (z t))
  have e : (fun t => f (z t)) = fun t => f (a.read (v t)) := by
    funext t
    exact p.detects (fun i => (a.predicts (z t) i).symm)
  rw [e]
  obtain ⟨b,δ,_,hd,g⟩ := (PowerError.coord (z:=v) (fun j => h (a.pick j))).map a.read
  exact local_decay C f _ hd g

variable {D' : Type} [NormedAddCommGroup D'] [NormedSpace ℂ D'] [FiniteDimensional ℂ D']
    (f' : D' →ₗ[ℂ] V) (z' : ℝ → D') (obs : I → ℝ → ℂ)

theorem measured_change
    (h : ∀ i, PowerError (fun t => obs i t - p.eval i (f (z t))))
    (h' : ∀ i, PowerError (fun t => obs i t - p.eval i (f' (z' t)))) :
    CutRemainder C (fun _ _ => 0) (fun t => f' (z' t) - f (z t)) := by
  let g : D' × D →ₗ[ℂ] V := f'.comp (LinearMap.fst ℂ _ _) - f.comp (LinearMap.snd ℂ _ _)
  apply measured_decay C p g (fun t => (z' t,z t))
  intro i
  simpa only [g,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.fst_apply,
    LinearMap.snd_apply,map_sub,sub_sub_sub_cancel_left] using (h i).sub (h' i)

#print axioms XuGap.SelectedSector.measured_decay
#print axioms XuGap.SelectedSector.measured_change
end XuGap.SelectedSector
