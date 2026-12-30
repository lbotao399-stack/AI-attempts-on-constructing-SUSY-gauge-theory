import LatticeDag.Split.Ring.Scalar

/-!
# The general nodes of `ScalarStep`, and the finite facts about a free model

Only statements. `stepOf` in `Recon/Compose/FreeStep.lean` reduces `ScalarStep M` to `ScalarFacts M` and to the general nodes.
-/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex Matrix GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit Function

abbrev Recon.Free.SL := GoT.SL2

namespace Recon.Free

variable {M : Free} {T : GoT.Theory}

/-! ## Weights and limits -/

/-- Weights of the two tori, for labels and for free vectors. -/
def TW (T : GoT.Theory) (l r : ℤ) (V : T.L) : Prop := ∀ w z : ℂˣ, T.rot (Sl2.dg w, Sl2.dg z) V = (((w ^ l : ℂˣ) : ℂ) * ((z ^ r : ℂˣ) : ℂ)) • V
def MW (M : Free) (N : ℕ) (l r : ℤ) (v : M.X N) : Prop := ∀ w z : ℂˣ, M.rot N (Sl2.dg w, Sl2.dg z) v = (((w ^ l : ℂˣ) : ℂ) * ((z ^ r : ℂˣ) : ℂ)) • v

/-- The limits of sequences in `B`. -/
def Lim (F : Frame M T) (N : ℕ) (σ : ℕ → ℕ) (B : Submodule ℂ T.L) : Submodule ℂ (M.X N) where
  carrier := {x | ∃ b : ℕ → T.L, (∀ i, b i ∈ B) ∧ F.To N σ b x}
  add_mem' := fun ⟨_, ha, la⟩ ⟨_, hb, lb⟩ => ⟨_, fun i => add_mem (ha i) (hb i), la.add lb⟩
  zero_mem' := ⟨_, fun _ => zero_mem _, Frame.To.zero⟩
  smul_mem' := fun c _ ⟨_, ha, la⟩ => ⟨_, fun i => Submodule.smul_mem _ c (ha i), la.smul c⟩

/-! ## The finite facts -/

/-- The inclusion of dimension three into dimension six. -/
def lift6 (M : Free) : M.X 6 →ₗ[ℂ] M.X 12 := M.inc 11 ∘ₗ M.inc 10 ∘ₗ M.inc 9 ∘ₗ M.inc 8 ∘ₗ M.inc 7 ∘ₗ M.inc 6

/-- The vectors of the table: `S = tr λλ`, its square, `K = det λ₊`, and the three fields of dimension five and weight `(-2, 2)`. -/
structure Table (M : Free) where
  S : M.X 6
  S2 : M.X 12
  K : M.X 9
  U : M.X 10
  G : M.X 10
  P : M.X 10

/-- **The free facts for `ScalarStep`.** -/
structure ScalarFacts (M : Free) (t : Table M) : Prop where
  count : ∀ N l r (v : M.X N), MW M N l r v → (N : ℤ) < |l| + |r| + 4 → v = 0
  six : ∀ v, M.δb 6 0 v = 0 → M.LS 6 0 v → ∃ a : ℂ, v = a • t.S
  twelve : ∀ v, M.δb 12 0 v = 0 → M.LS 12 0 v → ∃ (a b : ℂ) (w : M.X 11), v = a • lift6 M t.S + b • t.S2 + M.δb 11 0 w
  pair : ∃ a b : M.X 9, (∀ x y : ℂ, x • a + y • b = 0 → x = 0 ∧ y = 0) ∧ MW M 9 (-2) 3 a ∧ MW M 9 (-2) 3 b
  eight : ∃ v : M.X 8, v ≠ 0 ∧ MW M 8 3 1 v
  none8 : ∀ v, M.δb 8 0 v = 0 → MW M 8 3 0 v → v = 0
  nine : ∀ v, M.δb 9 0 v = 0 → MW M 9 3 0 v → ∃ c : ℂ, v = c • t.K
  ten : ∀ v, M.δb 10 0 v = 0 → MW M 10 (-2) 2 v → (∀ s, M.rot 10 (Sl2.lo s, 1) v = v) → ∃ x y z : ℂ, v = x • t.U + y • t.G + z • t.P
  shellU : ∃ g : MvPolynomial (Fin 2) ℂ, g.IsHomogeneous 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x y z : ℂ, ∃ w : M.X 11,
    M.br g 9 10 12 t.K (x • t.U + y • t.G + z • t.P) = (c * x) • t.S2 + M.δb 11 0 w
  shellG : ∀ E : M.X 9, E ≠ 0 → M.LS 9 3 E → M.δb 9 0 E = 0 → ∃ g : MvPolynomial (Fin 2) ℂ, g.IsHomogeneous 3 ∧ ∃ (v : M.X 8) (w : M.X 7),
    v ≠ 0 ∧ MW M 8 (-3) 1 v ∧ M.br g 9 10 8 E t.G = v + M.δb 7 0 w

/-! ## The general nodes -/

/-- **Averages.** A vector that is fixed modulo `L` has a fixed vector in its class modulo `L`. -/
def Mean : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : SL →* Module.End ℂ V), Sl2.Poly ρ → ∀ D L : Submodule ℂ V, FiniteDimensional ℂ D →
  (∀ A, ∀ v ∈ D, ρ A v ∈ D) → ∀ v ∈ D, (∀ A, ρ A v - v ∈ L) → ∃ v' ∈ D, v' - v ∈ L ∧ ∀ A, ρ A v' = v'

/-- The same for the left rotations and the right torus on free vectors. -/
def MeanLim : Prop := ∀ (M : Free) (T : GoT.Theory) (F : Frame M T), F.Free3 → LabelSpaces T → LabelRotations T →
  ∀ N (L : Submodule ℂ (M.X N)) v, (∀ A z, M.rot N (A, Sl2.dg z) v - v ∈ L) → ∃ v', v' - v ∈ L ∧ M.LS N 0 v'

/-- A scalar variation is the variation of a left scalar of right weight one. -/
def Primitive : Prop := ∀ T : GoT.Theory, LabelSpaces T → LabelRotations T → LabelRules T → ∀ n, ∀ V ∈ Var T n, (∀ g, T.rot g V = V) →
  ∃ Y ∈ T.dim n, T.LeftScalar 1 Y ∧ V = T.δb 0 Y

/-- A variation of weight `(l, r)` is the variation of a field of weight `(l, r + 1)`. -/
def VarWt : Prop := ∀ T : GoT.Theory, LabelSpaces T → LabelRotations T → LabelRules T → ∀ n l r, ∀ V ∈ Var T n, TW T l r V →
  ∃ Y ∈ T.dim n, TW T l (r + 1) Y ∧ V = T.δb 0 Y

/-- A field of a lowest left weight is fixed by the lowering rotations. -/
def Lowest : Prop := ∀ T : GoT.Theory, LabelSpaces T → LabelRotations T → ∀ n l r, ∀ V ∈ T.dim n, TW T l r V →
  (∀ l' < l, ∀ W ∈ T.dim n, TW T l' r W → W = 0) → ∀ s, T.rot (Sl2.lo s, 1) V = V

/-- If a space of labels that the tori preserve has no vector of weight `(l, r)`, then its limits have none. -/
def WeightLim : Prop := ∀ (M : Free) (T : GoT.Theory) (F : Frame M T), F.Free3 → LabelSpaces T → LabelRotations T → ∀ N σ (B : Submodule ℂ T.L),
    Tendsto σ atTop atTop →
  B ≤ T.dim N → (∀ w z, ∀ V ∈ B, T.rot (Sl2.dg w, Sl2.dg z) V ∈ B) → ∀ l r, (∀ V ∈ B, TW T l r V → V = 0) → ∀ v ∈ Lim F N σ B, MW M N l r v → v = 0

end Recon.Free
