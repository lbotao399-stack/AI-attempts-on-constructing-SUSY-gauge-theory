import TargetReconstruction.FluxInputs.SmearEstimate
import TargetReconstruction.FluxInputs.SmearOperator
import TargetReconstruction.Reconstruction.TubeShift
import TargetReconstruction.VacuumSectors.FromWightman

namespace TargetReconstruction.Flux
open MeasureTheory Filter Complex Paper Donor Recon
open scoped Topology InnerProductSpace
noncomputable section

namespace Smear

/-- The pullback of a compactly supported test has compact support. -/
theorem pull_compact {h : Test} (ch : HasCompactSupport h) : HasCompactSupport (pull h) :=
  ch.comp_homeomorph toOld.symm.toHomeomorph

/-- When the regularized difference vanishes in the limit, the fields obey the identity. -/
theorem of_residual {T : GoT.Theory} (c : Core T) (total : LocalCore.Total T.U T.localVectors)
    {W : Family T.L} (d : ∀ n v, LatticeGap.Continues T v (W n v))
    (J P Q B : T.L) {h f : Test} (ch : HasCompactSupport h) (cf : HasCompactSupport f)
    (lim : ∀ k m (l : Fin k → T.L) (r : Fin m → T.L), ∀ z ∈ tubeP k, ∀ w ∈ tubeP m,
      Tendsto (residual W l r J P Q B z w h f) (𝓝[>] 0) (𝓝 0))
    (ψ : T.U.smooth) :
    T.field J (pull h) (T.field P (pull f) ψ) -
      T.field Q (pull f) (T.field J (pull h) ψ) = T.field B (pull f) ψ := by
  obtain ⟨κ,hk⟩ := heatExists
  obtain ⟨A,a,_⟩ := allPointVectors T c κ hk
  refine extend c hk a total J P Q B (pull h) (pull f) ?_ ψ
  intro k m l r z hz w hw
  have x : Approaches T (fun _ => A k l z) (A k l z) := fun _ => tendsto_const_nhds
  have y : Approaches T (fun _ => A m r w) (A m r w) := fun _ => tendsto_const_nhds
  have sx := approach_shift c hk a l hz
  have sy := approach_shift c hk a r hw
  have sz (ε : ℝ) (he : 0 < ε) := shift_pos hz he.le
  have sw (ε : ℝ) (he : 0 < ε) := shift_pos hw he.le
  have first := two_limit c hk a d l r (fun _ => z) (fun ε => upAll ε w)
    (fun _ _ => hz) sw x sy J P (pull_compact ch) (pull_compact cf)
  have second := two_limit c hk a d l r (fun ε => upAll ε z) (fun _ => w)
    sz (fun _ _ => hw) sx y Q J (pull_compact cf) (pull_compact ch)
  have third := one_limit c hk a d l r (fun ε => upAll ε z) (fun ε => upAll ε w)
    sz sw sx sy B (pull_compact cf)
  exact tendsto_nhds_unique ((first.sub second).sub third)
    (lim k m (fun i => T.star (l i.rev)) r z hz w hw)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : GoT.PoincareRep H} {Ω : U.smooth}
  {φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth} {W : Family V}

/-- The donor continuation is invariant under common imaginary shifts. -/
theorem data (old : Old o U Ω φ W) : Data (new U Ω φ W) W where
  diff n v := (old.continues n v).1
  shift n v p hp a := tubeShift (plain o U Ω φ) old.fields old.spectrum n v _
    (old.continues n v) p hp (fun μ => if μ = 0 then a * I else 0)
  eq _ _ _ := rfl

/-- Integrating the pointwise jump gives the field commutator in the transported theory. -/
theorem transported (old : Old o U Ω φ W) {J : V} {D : V →ₗ[ℂ] V}
    (hj : Jump o (new U Ω φ W) J D) : Commutes o (new U Ω φ W) J D := by
  intro τ ρ R h f ht hp hr pr hf v ψ
  have core : Core (plain o U Ω φ) :=
    ⟨old.fields.vacuum_norm, old.fields.vacuum_trans,
      ⟨old.fields.field_bound,old.fields.field_star,old.fields.field_trans⟩,old.spectrum⟩
  have ch : HasCompactSupport h := by
    obtain ⟨t,b,ts,_,_,kb,e⟩ := pr
    exact profile_compact (time_compact ts) kb e
  refine of_residual core old.total old.continues J v (o.par v) (D v) ch (ball_compact hf) ?_ ψ
  intro k m l r z hz w hw
  exact residual_lim (data old) hj ht hp hr pr hf l r v hz hw

end Smear

/-- A uniform spatial jump on the tube implies the smeared commutator on the common domain. -/
theorem smearNode : SmearNode := by
  intro V _ _ o G _ T h r _ J D _ hj
  obtain ⟨U,Ω,φ,W,old,e⟩ := fromWightman V o T h r
  rw [e] at hj ⊢
  exact Smear.transported old hj

end
end TargetReconstruction.Flux
