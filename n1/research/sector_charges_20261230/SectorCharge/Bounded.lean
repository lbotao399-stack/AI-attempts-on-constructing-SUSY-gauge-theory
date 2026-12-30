import SectorCharge.Extend
import LatticeDag.SectorNodes

/-! # Operators with energy bounds

`Bdd B`: each energy norm of `B v` is bounded by an energy norm of `v`. Such an operator is zero when it is zero on a space that is dense in the energy
norms (`Bdd.zero`). -/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace SectorCharge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H}

def Bdd (B : Module.End ℂ U.smooth) : Prop :=
  ∀ k, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ v, ‖(U.energy k (B v) : H)‖ ≤ C * ‖(U.energy N v : H)‖

omit [CompleteSpace H] in
theorem Bdd.mul {A B : Module.End ℂ U.smooth} (a : Bdd A) (b : Bdd B) : Bdd (A * B) := fun k => by
  obtain ⟨C, N, C0, h⟩ := a k
  obtain ⟨D, M, D0, h'⟩ := b N
  refine ⟨C * D, M, mul_nonneg C0 D0, fun v => (h _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h' v) C0

omit [CompleteSpace H] in
theorem Bdd.smul {A : Module.End ℂ U.smooth} (a : Bdd A) (c : ℂ) : Bdd (c • A) := fun k => by
  obtain ⟨C, N, C0, h⟩ := a k
  refine ⟨‖c‖ * C, N, by positivity, fun v => ?_⟩
  rw [LinearMap.smul_apply, map_smul, Submodule.coe_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)

omit [CompleteSpace H] in
theorem bdd_zero : Bdd (0 : Module.End ℂ U.smooth) := fun k => ⟨0, 0, le_rfl, fun v => by simp⟩

section
variable (sp : U.SpectrumIn forwardCone)
include sp

theorem Bdd.add {A B : Module.End ℂ U.smooth} (a : Bdd A) (b : Bdd B) : Bdd (A + B) := fun k => by
  obtain ⟨C, N, C0, h⟩ := a k
  obtain ⟨D, M, D0, h'⟩ := b k
  refine ⟨C + D, max N M, add_nonneg C0 D0, fun v => ?_⟩
  rw [LinearMap.add_apply, map_add, Submodule.coe_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((h v).trans (mul_le_mul_of_nonneg_left (LimitForm.energy_mono sp (le_max_left _ _) v) C0))
    ((h' v).trans (mul_le_mul_of_nonneg_left (LimitForm.energy_mono sp (le_max_right _ _) v) D0)))

theorem Bdd.sub {A B : Module.End ℂ U.smooth} (a : Bdd A) (b : Bdd B) : Bdd (A - B) := by
  have : A - B = A + (-1 : ℂ) • B := LinearMap.ext fun v => by simp [sub_eq_add_neg]
  rw [this]; exact a.add sp (b.smul _)

theorem Bdd.sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ U.smooth} (a : ∀ i, Bdd (A i)) : Bdd (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bdd_zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (a i).add sp ih

theorem bdd_P (μ : Fin 4) : Bdd (U.P μ) := by
  have g : Bdd (U.gen (EuclideanSpace.single μ (1 : ℝ))) := fun k => by
    obtain ⟨K, N, K0, h⟩ := LimitForm.gen_bound sp k μ
    exact ⟨K, N, K0, h⟩
  exact g.smul _

end

theorem bdd_field {T : Theory} (hT : Fields T) (V : T.L) (h : Test) : Bdd (T.field V h) := fun k => by
  obtain ⟨N, q, -, qn, -, b⟩ := field_le' hT V k
  exact ⟨q h, N, qn h, fun v => b h v⟩

omit [CompleteSpace H] in
/-- A bounded linear map that is zero on a dense space is zero. -/
theorem zero_on {M : Submodule ℂ U.smooth} (dense : ∀ (u : U.smooth) k, ∀ s > 0, ∃ x ∈ M, ‖(U.energy k (u - x) : H)‖ < s)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (B : U.smooth →ₗ[ℂ] G) {C : ℝ} {N : ℕ} (C0 : 0 ≤ C)
    (b : ∀ v, ‖B v‖ ≤ C * ‖(U.energy N v : H)‖) (h : ∀ x ∈ M, B x = 0) (u : U.smooth) : B u = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun s s0 => ?_)
  obtain ⟨x, hx, hv⟩ := dense u N (s / (C + 1)) (by positivity)
  have e : B u = B (u - x) := by rw [map_sub, h x hx, sub_zero]
  rw [e, zero_add]
  refine (b _).trans ?_
  rw [lt_div_iff₀ (by positivity)] at hv
  nlinarith [norm_nonneg (U.energy N (u - x) : H)]

omit [CompleteSpace H] in
theorem Bdd.zero {M : Submodule ℂ U.smooth} (dense : ∀ (u : U.smooth) k, ∀ s > 0, ∃ x ∈ M, ‖(U.energy k (u - x) : H)‖ < s)
    {B : Module.End ℂ U.smooth} (b : Bdd B) (h : ∀ x ∈ M, B x = 0) : B = 0 := by
  obtain ⟨C, N, C0, b⟩ := b 0
  refine LinearMap.ext fun u => Subtype.ext ?_
  refine zero_on dense (U.smooth.subtype ∘ₗ B) (N := N) C0 (fun v => ?_) (fun x hx => ?_) u
  · have := b v
    rwa [Point.energy_zero] at this
  · rw [LinearMap.comp_apply, h x hx, map_zero]

omit [CompleteSpace H] in
/-- An operator with energy bounds keeps continuity in all energy norms. -/
theorem Bdd.cont {A : Module.End ℂ U.smooth} (a : Bdd A) {X : Type*} [TopologicalSpace X] {f : X → U.smooth}
    (hf : ∀ k, Continuous fun x => (U.energy k (f x) : H)) (k : ℕ) : Continuous fun x => (U.energy k (A (f x)) : H) := by
  obtain ⟨C, N, C0, b⟩ := a k
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have t : Tendsto (fun y => C * ‖(U.energy N (f y) : H) - U.energy N (f x)‖) (𝓝 x) (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.mp ((hf N).tendsto x))).const_mul C
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) t
  have := b (f y - f x)
  simpa only [map_sub, Submodule.coe_sub] using this

end SectorCharge
