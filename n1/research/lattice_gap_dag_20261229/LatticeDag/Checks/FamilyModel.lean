import LatticeDag.Energy.Family
import LatticeDag.Energy.Flux

/-! # Small checks: the hypotheses of `FamilyAnalysis` can be met, and what the core leaves say for trivial data -/

noncomputable section

open scoped Topology ENNReal
open MeasureTheory Filter Set LatticeGap LatticeDag.BoundsSplit

namespace LatticeDag.Energy

/-- A model with `Z_P = Z_A = 1` and a running coupling. -/
def trivialModel : Model where
  R := 80
  lo := 0
  hi := 10
  C₁ := 1
  k := 1
  K := 1
  V i := 2 ^ i
  F _ _ _ := 1
  FP _ _ _ := 1
  b i _ z := z - i
  q _ _ _ := 1

/-- The hypotheses of `FamilyAnalysis` are not contradictory. -/
theorem trivial_good : trivialModel.Good := by
  have en : ∀ i N δ, trivialModel.en i N δ = 0 := fun i N δ => by
    have : logDeriv (trivialModel.q i N) = 0 := by
      change logDeriv (fun _ : ℝ => (1 : ℝ)) = 0
      exact logDeriv_const 1
    simp [Model.en, this]
  have zero : ∀ {δ i c H r e}, trivialModel.At δ i c H r e → e = 0 := fun a => by
    have := a.energy
    simp only [en] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  exact
  { R := by norm_num [trivialModel]
    lo := le_rfl
    hi := by norm_num [trivialModel]
    C₁ := by norm_num [trivialModel]
    lt := by norm_num [trivialModel]
    V := fun i => by simp [trivialModel]
    size := ⟨0, fun i N => ⟨differentiableOn_const _, differentiableOn_const _, fun z _ => by simp [trivialModel]⟩⟩
    point := ⟨0, fun i N => ⟨0, by norm_num [trivialModel], by simp [trivialModel]⟩⟩
    real := fun i N δ _ => by simp [trivialModel]
    ratio := fun i N δ _ => by simp [trivialModel, Model.rat]
    twist := fun i δ _ ε hε => Eventually.of_forall fun N => by simp [trivialModel, hε.le]
    small := ⟨0, fun i _ N δ _ => by simp [trivialModel]⟩
    coupling := ⟨1, fun i N => ⟨(differentiable_id.sub_const _).differentiableOn, fun z _ => by simp [trivialModel, deriv_sub_const]⟩⟩
    rate := ⟨1, one_pos, fun i N x _ y _ _ => by simp [trivialModel]⟩
    volume := ⟨2, by norm_num, fun i => by simp [trivialModel, pow_succ, mul_comm]⟩
    same := fun _ _ => rfl
    shift := fun i N δ _ => ⟨δ - 1, ⟨by simp [trivialModel], by simp⟩, by simp [trivialModel]; ring⟩
    growth := fun η _ => ⟨0, fun i δ _ c _ H r e a => by simp [zero a]⟩
    sign := fun K ε hε => Eventually.of_forall fun i δ _ c _ H r e a _ => by simp [zero a, hε.le] }

/-- With `w = log Z_A` the clauses about `Z_A` hold with `H = 0`; then `EnergyGrowth` asks a uniform bound of the energy.
So the core leaves have to be proved for **one** `S`, that of the notes. -/
theorem growth_normalized {fam : CouplingFamily} (S : Disk fam) (hw : ∀ δ i N, S.w δ i N = Real.log (ZA fam δ i N)) (g : EnergyGrowth S) :
    ∃ C : ℝ, ∀ i, ∀ δ ∈ Ioo fam.lo fam.hi, ∀ c : ℕ → ℕ, StrictMono c → ∀ r e : ℝ, 0 < r →
      Tendsto (fun j => ratio ((fam.tr δ).size i (c j)) ((fam.tr δ).β i (c j))) atTop (𝓝 r) →
      Tendsto (fun j => energy (fam.tr δ) i (c j)) atTop (𝓝 e) → |e| ≤ C := by
  obtain ⟨C, hC⟩ := g 1 one_pos
  refine ⟨C, fun i δ hδ c hc r e h0 h1 h2 => ?_⟩
  have h : ∀ j, Real.exp (-S.w δ i (c j)) * ZA fam δ i (c j) = 1 := fun j => by
    have p := (ZA_eq fam δ i (c j)).1
    rw [hw, Real.exp_neg, Real.exp_log p, inv_mul_cancel₀ p.ne']
  have v : Tendsto (fun j => Real.exp (-S.w δ i (c j)) * ZA fam δ i (c j)) atTop (𝓝 (Real.exp (-(S.L i ^ 4 * 0)))) := by simp [h]
  simpa using hC i δ hδ c hc 0 r e ⟨h0, v, h1, h2⟩

end LatticeDag.Energy
