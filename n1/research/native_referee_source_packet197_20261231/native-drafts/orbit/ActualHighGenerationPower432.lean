import ActualHighFiniteGeneration432
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The actual mid-grid Taylor assembly and the literal generation
power. Four-dimensional root count, physical weight w, same
retained lower correction, and actual norm remainder. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Filter Paper
open scoped BigOperators Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {J : Type} [Fintype J]

/-- Literal four-dimensional root count cancels w-4, not a
second hard-grid factor. -/
theorem actualGenerationPowerBalance (M w ε : ℝ) (hM : 0<M) :
    M^(4:ℕ) * M^(w-4+ε) * M^(-w-1+8*ε) = M^(-1+9*ε) := by
  rw [← Real.rpow_natCast M 4, ← Real.rpow_add hM,
    ← Real.rpow_add hM]
  congr 1
  ring

/-- P is the actual finite-source subpower factor (after including
the finite basis coefficient norm), not a free normalization.
For ordinary interior q choose 9ε≤1/10 and P≤M^(1/10). -/
theorem actualGenerationPowerBound (M w ε P : ℝ)
    (hM : 1≤M) (hε : 9*ε≤1/10) (hP : 0≤P)
    (hsub : P≤M^(1/10:ℝ)) :
    P * (M^(4:ℕ) * M^(w-4+ε) * M^(-w-1+8*ε)) ≤ M^(-4/5:ℝ) := by
  have hp : 0<M := lt_of_lt_of_le zero_lt_one hM
  rw [actualGenerationPowerBalance M w ε hp]
  calc
    _ ≤ M^(1/10:ℝ)*M^(-1+9*ε) :=
      mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hp.le _)
    _ = M^((1/10:ℝ)+(-1+9*ε)) := (Real.rpow_add hp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM (by linarith)

/-- Actual finite generation from the physical mid-root Taylor
source. Each q has its own finite retained root set and coefficient
roster; all J spectators see the same roster. C is fixed for the
chosen finite weight/profile/spectator set. ActualHighFiniteGeneration
supplies local lower read from normalized tuned column matrix, and
this theorem supplies the macro step and epsilon selection. -/
theorem actualGenerationFromTaylorRows
    (M P : ℕ → ℝ) (w ε C : ℝ)
    (hM : ∀ q,1≤M q) (hlim : Tendsto M atTop atTop)
    (hP : ∀ q,0≤P q) (hsub : ∀ q,P q≤(M q)^(1/10:ℝ))
    (hε : 9*ε≤1/10) (hC : 0<C)
    (vec : Word V → H) (prefix suffix : J → Word V)
    (target : V × Test) (allowed : Set (Word V))
    (source : ∀ q, ∃ (m : ℕ) (X : Fin m → J → H)
      (rem : J → H) (a : Fin m → ℂ)
      (B : Fin m → LocalWordCombination V),
      (m:ℝ) ≤ C*(M q)^(4:ℕ) ∧
      (∀ z, B z ∈ Finsupp.supported ℂ ℂ allowed) ∧
      (∀ z, ‖a z‖ ≤ C*(M q)^(w-4+ε)) ∧
      (∀ z j, ‖X z j-actualLocalRead vec prefix suffix j (B z)‖ ≤
        C*P q*(M q)^(-w-1+8*ε)) ∧
      (∀ j, vec (prefix j ++ [target] ++ suffix j) =
        rem j + ∑ z, a z • X z j) ∧
      (∀ j, ‖rem j‖ ≤ C*(M q)^(-1:ℝ))) :
    ∀ η>0, ∃ B : LocalWordCombination V,
      B ∈ Finsupp.supported ℂ ℂ allowed ∧
      ∀ j, ‖vec (prefix j ++ [target] ++ suffix j) -
        actualLocalRead vec prefix suffix j B‖ ≤ η := by
  intro η hη
  have hrate : Tendsto (fun q=> (C+C^3)*(M q)^(-4/5:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C+C^3)).mul
      ((Real.tendsto_rpow_neg_atTop (show 0<(4/5:ℝ) by norm_num)).comp hlim)
  obtain ⟨q,hq⟩ := (hrate.eventually (gt_mem_nhds hη)).exists
  obtain ⟨m,X,rem,a,B,hm,hB,ha,hloc,hfull,hrem⟩ := source q
  have hmpos : 0<M q := lt_of_lt_of_le zero_lt_one (hM q)
  obtain ⟨D,hD,hd⟩ := actualTaylorMacroLowerRead X
    (fun j=>vec (prefix j ++ [target] ++ suffix j)) rem vec prefix suffix allowed a B hB
    (C*P q*(M q)^(-w-1+8*ε)) (C*(M q)^(w-4+ε)) (C*(M q)^(-1:ℝ))
    (by positivity) (by positivity) (by positivity) ha hloc hfull hrem
  refine ⟨D,hD,fun j => le_trans (hd j) ?_⟩
  simp only [Fintype.card_fin]
  have hb : (m:ℝ)*(C*(M q)^(w-4+ε))*(C*P q*(M q)^(-w-1+8*ε)) ≤
      C^3*(M q)^(-4/5:ℝ) := calc
    _ ≤ (C*(M q)^(4:ℕ))*(C*(M q)^(w-4+ε))*(C*P q*(M q)^(-w-1+8*ε)) := by
      gcongr
    _ = C^3*(P q*((M q)^(4:ℕ)*(M q)^(w-4+ε)*(M q)^(-w-1+8*ε))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (actualGenerationPowerBound _ _ _ _ (hM q) hε (hP q) (hsub q))
      (by positivity)
  have hrem' : C*(M q)^(-1:ℝ) ≤ C*(M q)^(-4/5:ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hM q) (by norm_num)) hC.le
  calc
    _ ≤ C*(M q)^(-4/5:ℝ)+C^3*(M q)^(-4/5:ℝ) := add_le_add hrem' hb
    _ = (C+C^3)*(M q)^(-4/5:ℝ) := by ring
    _ ≤ η := le_of_lt hq

/-- Exact binding to the eight angular shell rows, including the
original left prefix and right spectators. The admissible lower
roster is shared by all eight norm tests and preserves separated
support. This is precisely the gen operand of actualGeneratedShellZero. -/
theorem actualEightShellRowsGeneration
    (M P : ℕ → ℝ) (wgt ε C : ℝ)
    (hM : ∀ q,1≤M q) (hlim : Tendsto M atTop atTop)
    (hP : ∀ q,0≤P q) (hsub : ∀ q,P q≤(M q)^(1/10:ℝ))
    (hε : 9*ε≤1/10) (hC : 0<C)
    (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (low : V → Prop) (ok : Word V → Prop) (vec : Word V → H)
    (p : Word V) (e : V × Test) (w : Word V)
    (source : ∀ q, ∃ (m : ℕ) (X : Fin m → ShellIndex → H)
      (rem : ShellIndex → H) (a : Fin m → ℂ)
      (B : Fin m → LocalWordCombination V),
      (m:ℝ) ≤ C*(M q)^(4:ℕ) ∧
      (∀ z, B z ∈ Finsupp.supported ℂ ℂ
        {v | LowWord low v ∧ ok (p++v++w)}) ∧
      (∀ z, ‖a z‖ ≤ C*(M q)^(wgt-4+ε)) ∧
      (∀ z j, ‖X z j-actualLocalRead vec
        (fun j=>actualAngularEntry T ρ σ f hf hc j :: p)
          (fun _ : ShellIndex=>w) j (B z)‖ ≤
        C*P q*(M q)^(-wgt-1+8*ε)) ∧
      (∀ j, vec (actualAngularEntry T ρ σ f hf hc j :: (p ++ e :: w)) =
        rem j + ∑ z, a z • X z j) ∧
      (∀ j, ‖rem j‖ ≤ C*(M q)^(-1:ℝ))) :
    ∀ η > 0, ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → Word V),
      (∀ i, LowWord low (a i) ∧ ok (p ++ a i ++ w)) ∧
      ∀ j : ShellIndex,
        ‖vec (actualAngularEntry T ρ σ f hf hc j :: (p ++ e :: w)) -
          ∑ i, c i • vec (actualAngularEntry T ρ σ f hf hc j ::
            (p ++ a i ++ w))‖ ≤ η := by
  let prefix (j : ShellIndex) := actualAngularEntry T ρ σ f hf hc j :: p
  let suffix (_ : ShellIndex) := w
  let allowed : Set (Word V) := {v | LowWord low v ∧ ok (p++v++w)}
  intro η hη
  obtain ⟨B,hB,hread⟩ := actualGenerationFromTaylorRows M P wgt ε C hM hlim
    hP hsub hε hC vec prefix suffix e allowed (by simpa [prefix,suffix,allowed] using source) η hη
  obtain ⟨m,c,a,ha,he⟩ := actualCombinationToFiniteRoster vec prefix suffix allowed B hB
  refine ⟨m,c,a,ha,?_⟩
  intro j
  have h := hread j
  rw [he j] at h
  simpa [prefix,suffix] using h

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualGenerationPowerBalance
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualGenerationFromTaylorRows
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualEightShellRowsGeneration
