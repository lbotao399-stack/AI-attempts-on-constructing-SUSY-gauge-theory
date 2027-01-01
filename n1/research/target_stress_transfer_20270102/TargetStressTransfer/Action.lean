import TargetStressTransfer.Mollifier

/-! The field equation is tested only on a fixed sequence of shrinking compact smears. Its vectors belong to the original smooth domain. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
variable {ι : Type*} [Fintype ι]
def Plateau (φ : ι → GoT.Test → Field) (i : ι) (μ : Fin 4)
    (f : ι → GoT.Test) (g : GoT.Test) {R : ℝ} (p : 0 < R) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (n : ℕ) (v : U.smooth),
    charge U φ f p (φ i (approx g n) v) - φ i (approx g n) (charge U φ f p v) =
      z • φ i (diff μ (approx g n)) v

theorem middle_limit (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    {E : ℝ} (q : 0 < E) {R : ℝ} (p : 0 < R) (f : ι → GoT.Test)
    (i : ι) (μ : Fin 4) (g : GoT.Test) (z : ℂ)
    (eq : ∀ v : U.smooth, charge U φ f p (φ i g v) - φ i g (charge U φ f p v) =
      z • φ i (diff μ g) v) :
    Weak atTop (trunc (band U) (profile U (fun j => slice U (F j)) f p)
      (fun x => average U (slice U (F i) x) g) E)
      (z • average U (slice U (F i) (E/2)) (diff μ g)) := by
  apply middle U sp (charge_native U sp heat b f p) (native U sp heat (b i) g)
    (charge_graph U sp a _ _) (graph U sp (a i) g) q
  intro v
  rw [smul_apply,native U sp heat (b i) (diff μ g) (E/2) (by positivity)]
  have t := congrArg (fun w : U.smooth => band U (E/2) (w : H)) (eq (core U sp (E/2) v))
  simpa only [Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul] using t

variable [Nonempty ι]

theorem from_plateau (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (c : ∀ i, Recon.PointForm U κ (F i))
    {E L : ℝ} (q : 0 < E) (l : 0 < L) (f : ι → GoT.Test) (g : GoT.Test)
    (gm : mass g = 1) (gc : cost g = 1) (i : ι) (μ : Fin 4)
    (eq : Plateau U φ i μ f g (div_pos l q)) (N : ℕ) :
    LocalAction (band U) (spectral U F)
      (gradient U (fun j => slice U (F j)) (i,μ) (E/2))
      (derivatives f 0) (2^N * derivatives f N) E L N := by
  let T := fun j => slice U (F j)
  have coh : ∀ i, Compress (band U) (T i) := fun j => coherent U sp heat (c j)
  obtain ⟨z,z1,k⟩ := eq
  refine ⟨profile U T f (div_pos l q),fun n x => average U (T i x) (approx g n),
    fun n => z • average U (T i (E/2)) (diff μ (approx g n)),z*(-phase μ),
    transfer U sp coh f q l N, fun n => coherent_average U (coh i) _,?_,?_,?_,?_⟩
  · intro n x _
    apply (average_bound U _ _).trans
    rw [approx,unit_cost,gc,one_mul]
    exact le_height T i x
  · exact fun n => middle_limit U sp heat a b q _ f i μ _ z (k n)
  · rw [norm_mul,z1,norm_neg,phase_norm,one_mul]
  · have t := derivative_limit U sp (E := E/2) (A := T i (E/2))
      (coh i _ _ (by positivity) le_rfl) gm μ
    intro v w
    rw [mul_smul]
    have cv : Continuous (fun A : Op => A v) := by fun_prop
    exact tendsto_const_nhds.inner ((cv.tendsto _).comp (t.const_smul z))

end
end TargetStressTransfer

#print axioms TargetStressTransfer.Plateau
#print axioms TargetStressTransfer.middle_limit
#print axioms TargetStressTransfer.from_plateau
