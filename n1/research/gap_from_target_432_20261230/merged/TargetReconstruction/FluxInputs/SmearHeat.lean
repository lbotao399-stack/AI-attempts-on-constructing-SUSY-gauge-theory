import Recon.Proof.PairBoundary
import Recon.Proof.PointPairing
import Recon.Proof.TubeContinuation
import CoreClaim

namespace TargetReconstruction.Flux.Smear
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors Recon
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {T : Theory} {κ : ℝ → Test}
  {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- Convergence in all energy norms as the spacing decreases. -/
def Approaches (T : Theory) (u : ℝ → T.U.smooth) (v : T.U.smooth) : Prop :=
  ∀ n, Tendsto (fun ε => (T.U.energy n (u ε) : T.H)) (𝓝[>] 0) (𝓝 (T.U.energy n v : T.H))

variable {u : ℝ → T.U.smooth} {v : T.U.smooth}

/-- The zeroth energy norm is the Hilbert norm. -/
theorem Approaches.base (hu : Approaches T u v) :
    Tendsto (fun ε => (u ε : T.H)) (𝓝[>] 0) (𝓝 (v : T.H)) := by
  simpa [PoincareRep.energy] using hu 0

/-- Smearing a field respects convergence in energy norms. -/
theorem Approaches.field (hu : Approaches T u v) (c : Recon.Core T) (P : T.L) (h : Test) :
    Approaches T (fun ε => T.field P h (u ε)) (T.field P h v) :=
  field_lim_vector c.laws P h hu

/-- Heat operators converge strongly to the identity. -/
theorem heat_lim (c : Recon.Core T) (hk : IsHeat κ) (x : T.H) :
    Tendsto (fun ε => Band.smear T.U (κ ε) x) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨β,hβ,e⟩ := hk
  exact (damping T.H T.U c.spectrum β κ hβ e).2 x

/-- Applying a vanishing heat regularization preserves convergence in energy norms. -/
theorem Approaches.heat (hu : Approaches T u v) (c : Recon.Core T) (hk : IsHeat κ) :
    Approaches T (fun ε => Energy.act T.U (κ ε) (u ε)) v := by
  obtain ⟨β,hβ,e⟩ := hk
  obtain ⟨bound,lim⟩ := damping T.H T.U c.spectrum β κ hβ e
  intro n
  simp only [Energy.energy_act]
  change Tendsto (fun ε => Band.smear T.U (κ ε) (T.U.energy n (u ε))) _ _
  have d := tendsto_iff_norm_sub_tendsto_zero.mp (hu n)
  have r : Tendsto (fun ε => Band.smear T.U (κ ε)
      ((T.U.energy n (u ε) : T.H) - T.U.energy n v)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε hε using bound ε hε _) d
  simpa using r.add (lim (T.U.energy n v))

/-- A translated point vector converges in every energy norm. -/
theorem approach_shift (c : Recon.Core T) (hk : IsHeat κ) (a : PointField T κ A)
    {k : ℕ} (V : Fin k → T.L) {z} (hz : z ∈ tubeP k) :
    Approaches T (fun ε => A k V (upAll ε z)) (A k V z) := by
  have h : Approaches T (fun _ => A k V z) (A k V z) := fun _ => tendsto_const_nhds
  intro n
  refine ((h.heat c hk) n).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have eq : Energy.act T.U (κ ε) (A k V z) = A k V (upAll ε z) :=
    Subtype.ext (Pairing.heatPoints c hk a V hz hε)
  rw [eq]

/-- Equality tested against point vectors is preserved by moving a field to the left. -/
theorem test_step (c : Recon.Core T) (hk : IsHeat κ) (a : PointField T κ A)
    (x y : T.H) (h : ∀ k V z, z ∈ tubeP k → ⟪x,(A k V z : T.H)⟫_ℂ = ⟪y,(A k V z : T.H)⟫_ℂ)
    (P : T.L) (f : Test) (hf : HasCompactSupport f) (k : ℕ) (V : Fin k → T.L) (z) (hz : z ∈ tubeP k) :
    ⟪x,(T.field P f (A k V z) : T.H)⟫_ℂ = ⟪y,(T.field P f (A k V z) : T.H)⟫_ℂ := by
  have l := heat_lim c hk (T.field P f (A k V z))
  refine tendsto_nhds_unique (((tendsto_const_nhds (x := x)).inner l).congr' ?_)
    ((tendsto_const_nhds (x := y)).inner l)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have s := a.step k (Fin.cons P V) f hf ε hε z hz
  simp only [Fin.cons_succ, Fin.cons_zero] at s
  rw [← s, ← s]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    congrArg (f w * ·) (h _ _ _ (step_mem hz w hε)))

/-- Testing against the complex points separates smooth vectors. -/
theorem separate (c : Recon.Core T) (hk : IsHeat κ) (a : PointField T κ A)
    (total : LocalCore.Total T.U T.localVectors) (x y : T.U.smooth)
    (h : ∀ k V z, z ∈ tubeP k → ⟪(x:T.H),(A k V z : T.H)⟫_ℂ = ⟪(y:T.H),(A k V z : T.H)⟫_ℂ) :
    x = y := by
  have words (l : List (T.L × Test)) (hl : ∀ p ∈ l, HasCompactSupport p.2) :
      ⟪(x:T.H),((l.map fun p => T.field p.1 p.2).prod T.Ω : T.H)⟫_ℂ =
      ⟪(y:T.H),((l.map fun p => T.field p.1 p.2).prod T.Ω : T.H)⟫_ℂ := by
    induction l generalizing x y with
    | nil =>
      simpa only [a.zero, List.map_nil, List.prod_nil, Module.End.one_apply] using
        h 0 Fin.elim0 0 (mem_tubeP.mpr ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩)
    | cons p l ih =>
      have st := c.laws.field_star p.1 p.2 _ (GoT.Deriv.cj_apply p.2)
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, st, st]
      refine ih _ _ (fun k V z hz => ?_) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      rw [← st, ← st]
      exact test_step c hk a x y h p.1 p.2 (hl _ List.mem_cons_self) k V z hz
  apply Subtype.ext
  apply Dense.eq_of_inner_left ℂ total
  rintro _ ⟨v,hv,rfl⟩
  change ⟪(x:T.H),(v:T.H)⟫_ℂ = ⟪(y:T.H),(v:T.H)⟫_ℂ
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨l,hl,rfl⟩ := hv; exact words l hl
  | zero => simp
  | add _ _ _ _ hx hy => simp only [Submodule.coe_add, inner_add_right, hx, hy]
  | smul _ _ _ hx => simp only [Submodule.coe_smul, inner_smul_right, hx]

end
end TargetReconstruction.Flux.Smear
