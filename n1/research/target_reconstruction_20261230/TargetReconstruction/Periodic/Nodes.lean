import TargetReconstruction.Statements.LabelsFromPeriods

/-!
# The right angles from the periods: the nodes of the proof

`RightAnglesFromPeriods` is reduced to eight closed statements. `Compose.lean` proves that they give it.

* `CellNode`: the chessboard estimate on one torus, for abstract labels.
* `WordNode`: the correlations at a fixed long period satisfy `CellBound`.
* `SplitNode`: a test function is a sum of test functions with small supports.
* `ValueNode`: what the limit gives directly for the values of words.
* `BoundedNode`, `ChainNode`: words and chains in infinite volume, from the bound `CellBoundLimit`.
* `EnergyNode`: the energy bounds `RightAngles.bound`.
* `PointNode`: the clauses of `RightAngles` about points.

Source of the argument: `n1/research/chessboard_20261230` (there for the lattice, in Lean 4.19), and Operators §§1-3 of December. No node uses the cone, rotations that are no right angles, the vacuum energy or the reconstruction.
-/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

variable {V Λ : Type}

/-! ## Moving fields -/

/-- The reflection of the axis `μ`. -/
def mirror (μ : Fin 4) : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrRight 2 fun ν => if ν = μ then .neg ℝ else .refl ℝ ℝ

theorem mirror_apply (μ : Fin 4) (x : Space) (ν : Fin 4) : mirror μ x ν = if ν = μ then -x ν else x ν := by
  rw [mirror, LinearIsometryEquiv.piLpCongrRight_apply]; dsimp only; split <;> rfl

theorem flip_eq_mirror (x : Space) : TargetReconstruction.flip x = mirror 3 x := by
  ext ν; rw [mirror_apply]; by_cases h : ν = 3
  · subst h; simp [TargetReconstruction.flip]; ring
  · simp [TargetReconstruction.flip, h]

/-- The function `f`, moved by `a`. -/
def shift (a : Space) (f : Test) : Test := SchwartzMap.compSubConstCLM ℂ a f

theorem shift_apply (a : Space) (f : Test) (x : Space) : shift a f x = f (x - a) := rfl

/-- The function `f`, reflected and conjugate. -/
def mirrorT (μ : Fin 4) (f : Test) : Test :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mirror μ).toContinuousLinearEquiv f)

theorem mirrorT_apply (μ : Fin 4) (f : Test) (x : Space) : mirrorT μ f x = conj (f (mirror μ x)) := rfl

/-- `e'` is `e`, moved by `a`. -/
def ShiftOf (a : Space) (e e' : Λ × Test) : Prop := e'.1 = e.1 ∧ ∀ x : Space, e'.2 (x + a) = e.2 x

/-- `e'` is the reflected field: the label by `θ`, the function reflected and conjugate. -/
def MirrorOf (θ : Λ → Λ) (μ : Fin 4) (e e' : Λ × Test) : Prop := e'.1 = θ e.1 ∧ ∀ x : Space, e'.2 (mirror μ x) = conj (e.2 x)

/-- The largest derivative through the order `r`. -/
def size (r : ℕ) (f : Test) : ℝ := (Finset.range (r+1)).sup (SchwartzMap.seminorm ℂ 0) f

/-! ## Cells -/

/-- The cube of side `ℓ` with the number `n`, without a margin `ε`. -/
def Cell (ℓ ε : ℝ) (n : Fin 4 → ℤ) : Set Space := {x | ∀ μ, ℓ * n μ + ε ≤ x μ ∧ x μ ≤ ℓ * (n μ + 1) - ε}

/-- What is known about the fields in one cell: a finite set of labels, and the distance from each other and from the walls. -/
structure Kind (Λ : Type) where
  labels : Finset Λ
  ε : ℝ

/-- Each field `e` of the word lies in the cell `c e`, and has the kind of this cell. -/
structure InCells (ℓ : ℝ) (κ : (Fin 4 → ℤ) → Kind Λ) (c : Λ × Test → Fin 4 → ℤ) (w : List (Λ × Test)) : Prop where
  label : ∀ e ∈ w, e.1 ∈ (κ (c e)).labels
  pos : ∀ e ∈ w, 0 < (κ (c e)).ε ∧ (κ (c e)).ε ≤ 1
  supp : ∀ e ∈ w, tsupport e.2 ⊆ Cell ℓ (κ (c e)).ε (c e)
  sep : w.Pairwise fun e e' => c e = c e' → ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, (κ (c e)).ε ≤ ‖x - y‖

/-- The constants of a finite set of labels. -/
structure Constants (Λ : Type) where
  M : Finset Λ → ℝ
  K : Finset Λ → ℕ
  r : Finset Λ → ℕ
  one_le : ∀ A, 1 ≤ M A

/-- The product of the factors of the fields. The factor of a field depends on the kind of its own cell only. -/
def Constants.factors (C : Constants Λ) (κ : (Fin 4 → ℤ) → Kind Λ) (c : Λ × Test → Fin 4 → ℤ) (w : List (Λ × Test)) : ℝ :=
  (w.map fun e => C.M (κ (c e)).labels / (κ (c e)).ε ^ C.K (κ (c e)).labels * size (C.r (κ (c e)).labels) e.2).prod

/-! ## One torus, abstract labels -/

/-- The supports lie in the cube of side `d` around `0`, at the distance `δ` from its walls, and have the distance `δ` from each other. -/
structure Nice (d δ : ℝ) (w : List (Λ × Test)) : Prop where
  inside : ∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ d / 2 - δ
  sep : w.Pairwise fun e e' => ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, δ ≤ ‖x - y‖

/-- The facts about the absolute value `l` of a correlation on the torus of period `d` that the chessboard estimate uses. -/
structure BoxLaws (d : ℝ) (θ : Fin 4 → Λ → Λ) (l : List (Λ × Test) → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ l w
  nil : l [] ≤ 1
  perm : ∀ δ w w', 0 < δ → Nice d δ w → w.Perm w' → l w' = l w
  /-- All fields are moved by `a`, and each of them by a number of periods. -/
  wrap : ∀ δ (a : Space) (w w' : List (Λ × Test)), 0 < δ → Nice d δ w → Nice d δ w' →
    List.Forall₂ (fun e e' => ∃ n : Fin 4 → ℤ, ShiftOf (a + d • (WithLp.toLp 2 fun μ => (n μ : ℝ))) e e') w w' → l w' = l w
  /-- The inequality of Schwarz for the reflection of the axis `μ`. -/
  refl : ∀ δ μ (a a' b b' : List (Λ × Test)), 0 < δ → Nice d δ a → Nice d δ b → (∀ e ∈ a, ∀ x ∈ tsupport e.2, δ ≤ x μ) → (∀ e ∈ b, ∀ x ∈ tsupport e.2, δ ≤ x μ) →
    List.Forall₂ (MirrorOf (θ μ) μ) a a' → List.Forall₂ (MirrorOf (θ μ) μ) b b' → l (a' ++ b) ^ 2 ≤ l (a' ++ a) * l (b' ++ b)

/-- The estimate for many separated fields, with the constants `C`, `K`, `r`. -/
def Many (d : ℝ) (l : List (Λ × Test) → ℝ) (A : Finset Λ) (C : ℝ) (K r : ℕ) : Prop :=
  ∀ (ε : ℝ) w, 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Nice d ε w → l w ≤ Real.exp (C * d ^ 4) * (w.map fun e => C / ε ^ K * size r e.2).prod

/-- **The chessboard estimate.** The factor for the volume of the torus is replaced by one factor for the volume of a cell for each field. -/
def CellNode : Prop :=
  ∀ (Λ : Type) (θ : Fin 4 → Λ → Λ) (l : List (Λ × Test) → ℝ) (d ℓ : ℝ) (H : ℕ) (𝓛 : Finset Λ), BoxLaws d θ l → (∀ μ v, θ μ (θ μ v) = v) → 0 < ℓ → 1 ≤ H → d = 2 * H * ℓ →
    (∀ μ, ∀ v ∈ 𝓛, θ μ v ∈ 𝓛) → (∃ C K r, Many d l 𝓛 C K r) →
    ∀ (κ : (Fin 4 → ℤ) → Kind Λ) (C : (Fin 4 → ℤ) → ℝ) (K r : (Fin 4 → ℤ) → ℕ), (∀ n, (κ n).labels ⊆ 𝓛) → (∀ n μ, ∀ v ∈ (κ n).labels, θ μ v ∈ (κ n).labels) → (∀ n, 0 < (κ n).ε ∧ (κ n).ε ≤ 1) →
      (∀ n, Many d l (κ n).labels (C n) (K n) (r n)) →
      ∀ (c : Λ × Test → Fin 4 → ℤ) w, InCells ℓ κ c w → (∀ e ∈ w, ∀ μ, -(H:ℤ) ≤ c e μ ∧ c e μ < H) → (∀ e ∈ w, size (r (c e)) e.2 ≤ 1) →
        l w ≤ (w.map fun e => Real.exp (|C (c e)| * ℓ ^ 4) * max 1 (|C (c e)| / (κ (c e)).ε ^ K (c e))).prod

/-! ## Correlations -/

section
variable [AddCommGroup V] [Module ℂ V]

/-- **Cells of the side `ℓ` at a fixed long period.** How long the period has to be depends on the word; the constants do not. -/
def CellBound (ℓ : ℝ) (S : ℕ → Word V → ℂ) : Prop :=
  ∃ C : Constants V, ∀ κ c w, InCells ℓ κ c w → ∀ᶠ i in atTop, ‖S i w‖ ≤ C.factors κ c w

/-- **Cells of the side `ℓ` in infinite volume.** -/
def CellBoundLimit (ℓ : ℝ) (G : Points V) : Prop :=
  ∃ C : Constants V, ∀ κ c w, Decreasing w → InCells ℓ κ c w → ‖value G w‖ ≤ C.factors κ c w

/-- What the limit of the periods gives directly for the values of words with decreasing times. -/
structure ValueLaws (o : Ops V) (G : Points V) : Prop where
  empty : value G [] = 1
  linear_label : ∀ (u u' : Word V) (z : ℂ) v v' f, Decreasing (u ++ (v,f) :: u') →
    value G (u ++ (z • v + v', f) :: u') = z * value G (u ++ (v,f) :: u') + value G (u ++ (v',f) :: u')
  linear_test : ∀ (u u' : Word V) (z : ℂ) v f f', Decreasing (u ++ (v,f) :: u') → Decreasing (u ++ (v,f') :: u') →
    value G (u ++ (v, z • f + f') :: u') = z * value G (u ++ (v,f) :: u') + value G (u ++ (v,f') :: u')
  translation : ∀ (a : Space) (w w' : Word V), Decreasing w → List.Forall₂ (ShiftOf a) w w' → value G w' = value G w
  positive : ∀ n (c : Fin n → ℂ) (w w' : Fin n → Word V), (∀ k, Past (w k)) → (∀ k, Reflected o (w k) (w' k)) → ∃ r : ℝ, 0 ≤ r ∧ form G c c w' w = r
  real : ∀ w w', Decreasing w → Reflected o w w' → value G w' = conj (value G w)
  star_star : ∀ (u u' : Word V) v f, Decreasing (u ++ (v,f) :: u') → value G (u ++ (o.star (o.star v), f) :: u') = value G (u ++ (v,f) :: u')

end

/-- The chessboard estimate for the correlations at the periods. -/
def WordNode : Prop :=
  CellNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o d S →
    ∀ ℓ > 0, (∀ᶠ i in atTop, ∃ H : ℕ, d i = 2 * H * ℓ) → CellBound ℓ S

/-- The limit of the laws at the periods. -/
def ValueNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o d S → SmoothLimit G S → ValueLaws o G

/-! ## Infinite volume -/

/-- A test function is a sum of test functions with supports in cubes of side `2a`. The sum of their sizes is at most a power of `1/a`. -/
def SplitNode : Prop :=
  ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ f : Test, HasCompactSupport f → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ (n : ℕ) (b : Fin n → Space) (g : Fin n → Test), f = ∑ i, g i ∧ (∀ i, tsupport (g i) ⊆ tsupport f ∧ ∀ x ∈ tsupport (g i), ∀ μ, |x μ - b i μ| ≤ a) ∧
      ∑ i, size r (g i) ≤ C / a ^ N * s.sup (schwartzSeminormFamily ℂ Space ℂ) f

/-- The time axis. -/
def e₃ : Space := EuclideanSpace.single 3 1

/-- The word `w`, moved into the past by `t`. -/
def back (t : ℝ) (w : Word V) : Word V := w.map fun e => (e.1, shift (-t • e₃) e.2)

/-- The factors `F k` grow at most like `X ^ k`. -/
def Grows (X : ℝ) (F : ℕ → ℂ) : Prop := ∃ B : ℝ, ∀ k, ‖F k‖ ≤ B * X ^ k

section
variable [AddCommGroup V] [Module ℂ V]

/-- The field number `j` of a chain, at the time `-(2j+1)e`. -/
def link (o : Ops V) (e : ℝ) (v : V) (g : Test) (j : ℕ) : V × Test :=
  if Even j then (o.star v, shift (-((2 * j + 1) * e) • e₃) (mirrorT 3 g)) else (v, shift (-((2 * j + 1) * e) • e₃) g)

/-- The chain of `k` fields: in turn the reflected field and the field `(v,g)`, at the times `-e, -3e, -5e, …`. -/
def chain (o : Ops V) (e : ℝ) (v : V) (g : Test) (k : ℕ) : Word V := (List.range k).map (link o e v g)

end

/-- What `ChainNode` gives for the label `v`. -/
def ChainBound {V : Type} [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (ℓ : ℝ) (v : V) : Prop :=
  ∃ (C : ℝ) (K r : ℕ), 0 ≤ C ∧ ∀ (m : ℕ) (e : ℝ), 0 < m → ℓ = 2 * m * e → 0 < e → e ≤ 1 → ∀ (g : Test) (b : Space), HasCompactSupport g → b 3 = 0 →
      (∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) → ∀ u u' : Word V, Decreasing (u ++ u') → (∀ p ∈ u, ∀ x ∈ tsupport p.2, 0 < x 3) → (∀ p ∈ u', ∀ x ∈ tsupport p.2, x 3 < 0) →
        Grows (C / e ^ K * size r g) fun k => value G (u ++ chain o e v g k ++ back (2 * k * e) u')

/-- **A chain between two words grows at most like the power of its length**, with a factor that depends on the field of the chain only, not on the words. `g` is a function near time zero. The chain has many fields in each cell. -/
def ChainNode : Prop :=
  SplitNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (ℓ : ℝ), 0 < ℓ → ValueLaws o G → CellBoundLimit ℓ G → ∀ v : V, ChainBound o G ℓ v

/-- **The matrix elements of the translations are bounded for large times**: the clause `RightAngles.bounded`. -/
def BoundedNode : Prop :=
  SplitNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (ℓ : ℝ), 0 < ℓ → ValueLaws o G → CellBoundLimit ℓ G → ∀ w w' : Word V, Past w → Past w' → ∀ u, Reflected o w u →
    ∃ C : ℝ, ∀ t ≥ 0, ‖value G (u ++ back t w')‖ ≤ C

/-- **The energy bounds**, by the inequality of Schwarz in the Hilbert space of the correlations, from the growth of chains. The conclusion is the clause `RightAngles.bound`. -/
def EnergyNode : Prop :=
  SplitNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (ℓ : ℝ), 0 < ℓ → ValueLaws o G → (∀ v, ChainBound o G ℓ v) →
    (∀ w w' : Word V, Past w → Past w' → ∀ u, Reflected o w u → ∃ C : ℝ, ∀ t ≥ 0, ‖value G (u ++ back t w')‖ ≤ C) →
    ∀ v, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h →
      (∀ x ∈ tsupport h, |x 3| ≤ ε/2) → ∀ n m (c : Fin n → ℂ) (d : Fin m → ℂ) (w w' e : Fin n → Word V) (u u' e' : Fin m → Word V),
        (∀ i, Past (w i) ∧ Reflected o (w i) (w' i) ∧ ∃ l, Earlier ε (w i) l ∧ Reflected o l (e i)) →
        (∀ j, Past (u j) ∧ Reflected o (u j) (u' j) ∧ Earlier ε (u j) (e' j)) →
        ‖form G c d e fun j => (v,h) :: e' j‖ ≤ C / ε^N * s.sup (schwartzSeminormFamily ℂ Space ℂ) h * √(form G c c w' w).re * √(form G d d u' u).re

/-! ## Points -/

/-- The clauses of `RightAngles` about points. -/
structure PointClauses {V : Type} [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) : Prop where
  empty : ∀ y v, G 0 y v = 1
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = v i →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = G k y v
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = -v i → o.par (v j) = -v j →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = -G k y v
  translation : ∀ k (a : Space) y v, Function.Injective y → G k (fun j => y j + a) v = G k y v
  rotation : ∀ k (A B : SL2), RightAngle A B → ∀ y y' : Fin k → Space, Function.Injective y → (∀ j, quaternion (y' j) = A.val * quaternion (y j) * B.valᵀ) →
    ∀ v, G k y' (fun j => o.rot (A,B) (v j)) = G k y v
  null_star : ∀ v, IsNull G v → IsNull G (o.star v)
  star_star : ∀ v, IsNull G (o.star (o.star v) - v)
  star_rot : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))

/-- Points at different times are limits of small supports, and the points with different times are dense. -/
def PointNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ),
    PeriodicLaws o d S → SmoothLimit G S → ValueLaws o G → PointClauses o G

end
end TargetReconstruction.Periodic
