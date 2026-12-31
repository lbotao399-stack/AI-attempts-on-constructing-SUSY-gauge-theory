import TargetReconstruction.Statements.EnergyInputs
import TargetReconstruction.WordInputs
import TargetReconstruction.Cone.UpperVacuum

/-!
# `EnergyInputs` and `WordInputs` are equivalent as statements of existence

`WordInputs` give `EnergyInputs` with a model whose partition functions are constant. So the text of `EnergyInputs` alone does not say that its model comes from a lattice. Nothing else uses this file.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

/-- The vacuum energy density is not negative. If it were, `UpperFluxLaws` would hold, and then it is zero. -/
theorem CurrentCore.energy_nonneg (D : CurrentCore) : 0 ≤ D.energy := by
  by_contra h
  have f : UpperFluxLaws D.o (pointsOf D.W) D.j D.δ D.z D.y := ⟨D.flux, (not_le.1 h).le⟩
  have P := labelsFromPeriods D.V D.o D.o' D.j D.d D.δ D.z D.y D.w _ D.R D.n D.p D.C D.periodic (D.words.toSmooth pointsFromWords D.periodic) D.variation D.labels D.laws f
  have v := (Cone.rightUpperVacuum D.V D.o D.o' _ D.j D.d D.δ _ D.z D.y D.w (rightAnglesFromPeriods D.V D.o _ D.p D.C D.periodic P) D.labels D.laws f).vacuum
  exact h (by simp [CurrentCore.energy, v])

/-- The model with `Z_A = Z_P = 1`. -/
def flatModel : Energy.Model where
  R := 16
  lo := 0
  hi := 2
  C₁ := 1
  k := 1
  K := 0
  V i := 2 ^ i
  F _ _ _ := 1
  FP _ _ _ := 1
  b _ _ z := z
  q _ _ _ := 1

theorem flat_en (i N : ℕ) (δ : ℝ) : flatModel.en i N δ = 0 := by
  simp [Energy.Model.en, flatModel, logDeriv]

theorem flat_energy {δ : ℝ} {i : ℕ} {c : ℕ → ℕ} {H r e : ℝ} (h : flatModel.At δ i c H r e) : e = 0 :=
  tendsto_nhds_unique h.energy (by simp only [flat_en]; exact tendsto_const_nhds)

theorem flat_good : flatModel.Good where
  R := by norm_num [flatModel]
  lo := by norm_num [flatModel]
  hi := by norm_num [flatModel]
  C₁ := by norm_num [flatModel]
  lt := by norm_num [flatModel]
  V i := by simp [flatModel]
  size := ⟨0, fun i N => by simp [flatModel]⟩
  point := ⟨0, fun i N => ⟨0, by norm_num [flatModel], by simp [flatModel]⟩⟩
  real i N δ _ := by simp [flatModel]
  ratio i N δ _ := by simp [flatModel, Energy.Model.rat]
  twist i δ _ ε hε := Eventually.of_forall fun N => by simp [flatModel, hε.le]
  small := ⟨0, fun i _ N δ _ => by simp [flatModel]⟩
  coupling := ⟨1, fun i N => ⟨differentiableOn_id, fun z _ => by simp [flatModel]⟩⟩
  rate := ⟨1, one_pos, fun i N x _ y _ _ => by simp [flatModel]⟩
  volume := ⟨2, by norm_num, fun i => by simp [flatModel, pow_succ, mul_comm]⟩
  same i N := rfl
  shift i N δ hδ := ⟨δ, ⟨by simp [flatModel], le_rfl⟩, rfl⟩
  growth η _ := ⟨0, fun i δ _ c _ H r e h => by simp [flat_energy h]⟩
  sign K ε hε := Eventually.of_forall fun i δ _ c _ H r e h _ => by simp [flat_energy h, hε.le]

def WordInputs.toCore (X : WordInputs) : LatticeCore where
  V := X.V
  o := X.o
  o' := X.o'
  j := X.j
  d := X.d
  δ := X.δ
  z := X.z
  y := X.y
  w := X.w
  W := X.W
  c := X.c
  N := X.N
  a := X.a
  β := X.β
  Z := X.Z
  p := X.p
  C := X.C
  R := X.R
  n := X.n
  countable := X.countable
  limit := X.limit
  periodic := X.periodic
  words := X.words
  variation := X.variation
  labels := X.labels
  laws := X.laws
  flux := X.flux.flux
  interaction := X.interaction

theorem energyInputs_of_word (X : WordInputs) : Nonempty EnergyInputs := by
  refine ⟨⟨flatModel, flat_good, fun c q _ _ => Eventually.of_forall fun δ s _ H r e B hA _ => ⟨X.toCore, 1, id, one_pos, strictMono_id, ?_⟩⟩⟩
  have h0 : X.toCore.energy = 0 := le_antisymm X.flux.vacuum X.toCore.energy_nonneg
  have h1 : e = fun _ => 0 := funext fun n => flat_energy (hA n)
  simp [h0, h1]

/-- As statements of existence the two inputs are equivalent, given the closed statement `Selection`. -/
theorem energyInputs_iff (h : Energy.Selection) : Nonempty EnergyInputs ↔ Nonempty WordInputs :=
  ⟨fun ⟨I⟩ => wordInputs_of_energy h I, fun ⟨X⟩ => energyInputs_of_word X⟩

end
end TargetReconstruction
