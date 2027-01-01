import Paper.Target

/-!
# From Euclidean correlations to the target: statements

Closed statements for Steps 19 to 22 and for the choice of sequences, in the types of `Paper.Target`. This file has definitions
only; every statement is a `Prop` with its own name. No statement mentions the renormalization group. What the earlier steps have to supply is a
hypothesis.

**Labels.** The fields are labelled by a complex vector space `V`, not by the labels of `Paper.Field`. The target is the
case `V = Field → ℂ` (section 4). A larger `V`, for example all local fields, uses the same theorems, and `Restriction`
leads from it to the target.

**Conventions** are those of `Paper.Target`. Index `3` is time. In a word `φ₁(y₁) ⋯ φ_k(y_k) Ω` the Euclidean times decrease from left to
right. `G k y v` is the analytic continuation of the vacuum expectation value at the point `Paper.euclidean y`, for labels
of the theory in real time. So the factor `Paper.timeFactor` does not occur in `G`; it enters only in `Paper.QuantumTheory.schwinger`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

abbrev SL2 := SpecialLinearGroup (Fin 2) ℂ
abbrev Test := 𝓢(Space, ℂ)

/-- `B` is the complex conjugate of `A`. -/
def IsConj (A B : SL2) : Prop := B.val = A.val.map conj

/-! ## 1. Labels and theories -/

/-- The operations on labels: the adjoint and an action of `SL(2,ℂ) × SL(2,ℂ)`. The pairs `(A, Ā)` give the Lorentz group, and the pairs of
unitary matrices give `Spin(4)`. The action is polynomial, so each of the two determines the other. -/
structure Ops (V : Type) [AddCommGroup V] [Module ℂ V] where
  star : V →ₛₗ[starRingEnd ℂ] V
  rot : SL2 × SL2 →* Module.End ℂ V
  finite : ∀ v, ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ v ∈ W ∧ ∀ g, ∀ w ∈ W, rot g w ∈ W
  polynomial : ∀ (v : V) (r : V →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ A B : SL2,
    r (rot (A,B) v) = p.eval fun i => if i.1 then A.val i.2.1 i.2.2 else B.val i.2.1 i.2.2

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- Fermion parity: `1` on bosonic labels, `-1` on fermionic ones. -/
def Ops.par (o : Ops V) : Module.End ℂ V := o.rot (-1,-1)

/-- `Paper.QuantumTheory` with labels in `V`. -/
structure Theory (V : Type) where
  H : Type
  [group : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  vacuum : H
  domain : Submodule ℂ H
  field : V → Test → domain →ₗ[ℂ] domain
  poincare : Space → SL2 → H ≃ₗᵢ[ℂ] H
  continued : {k : ℕ} → (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ
attribute [instance] Theory.group Theory.inner Theory.complete

/-- As `Paper.QuantumTheory.momentum`. -/
def Theory.momentum (T : Theory V) (μ : Fin 4) (ψ : T.H) : T.H :=
  -I • deriv (fun t : ℝ => T.poincare (t • EuclideanSpace.single μ 1) 1 ψ) 0

/-- As `Paper.QuantumTheory.word`. -/
def Theory.word (T : Theory V) (w : List (V × Test)) (ψ : T.domain) : T.domain :=
  w.foldr (fun e χ => T.field e.1 e.2 χ) ψ

/-- The spectrum lies in the closed forward cone: the clause `spectrum` of `Paper.IsWightman`. -/
def ForwardCone {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Space → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ f : Test, (∀ p : Space, 0 ≤ p 3 → 0 ≤ lorentzForm p p → ∫ a : Space, exp (I * lorentzForm p a) * f a = 0) →
    ∀ ψ, ∫ a : Space, f a • U a ψ = 0

/-- The clauses of `Paper.IsWightman`, without `vacuum_unique`, for labels in `V`. The clause `antisymmetric` is about the
labels of the target and stands in section 4. -/
structure Wightman (o : Ops V) (T : Theory V) : Prop where
  vacuum_unit : ‖T.vacuum‖ = 1
  vacuum_mem : T.vacuum ∈ T.domain
  cyclic : Dense (Submodule.span ℂ {ψ : T.H | ∃ w, ψ = T.word w ⟨T.vacuum,vacuum_mem⟩} : Set T.H)
  linear : ∀ v (z : ℂ) f g ψ, T.field v (z • f + g) ψ = z • T.field v f ψ + T.field v g ψ
  linear_label : ∀ (z : ℂ) v w f ψ, T.field (z • v + w) f ψ = z • T.field v f ψ + T.field w f ψ
  tempered : ∀ v (ψ χ : T.domain), Continuous fun f => ⟪(ψ:T.H), T.field v f χ⟫_ℂ
  adjoint : ∀ v f g (ψ χ : T.domain), (∀ x, g x = conj (f x)) →
    ⟪(T.field v f ψ : T.H), χ⟫_ℂ = ⟪(ψ:T.H), T.field (o.star v) g χ⟫_ℂ
  poincare_one : T.poincare 0 1 = .refl ℂ T.H
  poincare_mul : ∀ (a b : Space) A B,
    T.poincare (a + WithLp.toLp 2 (lorentz A *ᵥ b.ofLp)) (A*B) = (T.poincare b B).trans (T.poincare a A)
  poincare_continuous : ∀ ψ, Continuous fun p : Space × SL2 => T.poincare p.1 p.2 ψ
  poincare_domain : ∀ a A, ∀ ψ ∈ T.domain, T.poincare a A ψ ∈ T.domain
  momentum_domain : ∀ μ, ∀ ψ ∈ T.domain, DifferentiableAt ℝ (fun t : ℝ => T.poincare (t • EuclideanSpace.single μ 1) 1 ψ) 0
  spectrum : ForwardCone fun a => T.poincare a 1
  vacuum_invariant : ∀ a A, T.poincare a A T.vacuum = T.vacuum
  covariant : ∀ a A B v f g (ψ χ : T.domain), IsConj A B →
    (∀ x : Space, g (a + WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) = f x) → T.poincare a A ψ = χ →
    T.poincare a A (T.field v f ψ) = T.field (o.rot (A,B) v) g χ
  local_even : ∀ v w (f g : Test), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) →
    o.par v = v → ∀ ψ, T.field v f (T.field w g ψ) = T.field w g (T.field v f ψ)
  local_odd : ∀ v w (f g : Test), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) →
    o.par v = -v → o.par w = -w → ∀ ψ, T.field v f (T.field w g ψ) = -T.field w g (T.field v f ψ)
  analytic : ∀ {k} (v : Fin k → V), DifferentiableOn ℂ (T.continued v) (tube k)
  boundary : ∀ {k} (v : Fin k → V) (h : Fin k → Test),
    (∀ ε > 0, Integrable fun x : Fin k → Space => (∏ j, h j (x j)) * T.continued v (shifted ε x)) ∧
    Tendsto (fun ε => ∫ x : Fin k → Space, (∏ j, h j (x j)) * T.continued v (shifted ε x)) (𝓝[>] 0)
      (𝓝 ⟪T.vacuum, T.word (List.ofFn fun j => (v j,h j)) ⟨T.vacuum,vacuum_mem⟩⟫_ℂ)

/-- The clause `vacuum_unique` of `Paper.IsWightman`. -/
def Theory.Unique (T : Theory V) : Prop := ∀ ψ, (∀ a, T.poincare a 1 ψ = ψ) → ∃ z : ℂ, ψ = z • T.vacuum

/-- What the reconstruction gives beyond `Wightman`, for all vectors of finite energy: the domain is the space of smooth
vectors of the translations, the fields are bounded by powers of `E = 1 + P₃`, and the words with compact supports are dense in the norm of each
power. Step 28 needs these bounds. -/
structure Regular (T : Theory V) : Prop where
  smooth : ∀ ψ, ψ ∈ T.domain ↔ ContDiff ℝ ∞ fun a => T.poincare a 1 ψ
  bounds : ∃ E : T.domain →ₗ[ℂ] T.domain, (∀ ψ, (E ψ : T.H) = ψ + T.momentum 3 ψ) ∧
    (∀ v, ∃ N : ℕ, ∀ n : ℕ, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (f : Test) ψ,
      ‖((E^n) (T.field v f ψ) : T.H)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ Space ℂ) f * ‖((E^(n+N)) ψ : T.H)‖) ∧
    ∀ (Ω : T.domain), (Ω:T.H) = T.vacuum → ∀ (ψ : T.domain) (n : ℕ), ∀ s > 0,
      ∃ χ ∈ Submodule.span ℂ {χ : T.domain | ∃ w : List (V × Test), (∀ e ∈ w, HasCompactSupport e.2) ∧ χ = T.word w Ω},
        ‖((E^n) (ψ - χ) : T.H)‖ < s

/-! ## 2. Reconstruction (Steps 19 and 20) -/

/-- Correlation functions at Euclidean points. Only pairwise different points matter. -/
abbrev Points (V : Type) [AddCommGroup V] [Module ℂ V] := ∀ k : ℕ, (Fin k → Space) → MultilinearMap ℂ (fun _ : Fin k => V) ℂ

/-- The labels whose field vanishes beside all fields at other points. -/
def IsNull (G : Points V) (v : V) : Prop :=
  ∀ k (i : Fin k) (w : Fin k → V) y, Function.Injective y → G k y (Function.update w i v) = 0

abbrev Word (V : Type) := List (V × Test)

/-- The value of a word of smeared fields. -/
def value (G : Points V) (w : Word V) : ℂ :=
  ∫ y : Fin w.length → Space, (∏ j, (w.get j).2 (y j)) * G w.length y fun j => (w.get j).1

/-- The reflection of the time. -/
def flip (y : Space) : Space := y - (2 * y 3) • EuclideanSpace.single 3 1

/-- Compact supports, with times that decrease from left to right. -/
def Decreasing (w : Word V) : Prop :=
  (∀ e ∈ w, HasCompactSupport e.2) ∧ w.Pairwise fun e e' => ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, y 3 < x 3

/-- A word that creates a vector from the vacuum: decreasing, and at negative times. -/
def Past (w : Word V) : Prop := Decreasing w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, x 3 < 0

/-- `w'` is the reflected word: adjoint labels, reflected and conjugate functions, reversed order. -/
def Reflected (o : Ops V) (w w' : Word V) : Prop :=
  List.Forall₂ (fun e e' => e'.1 = o.star e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) w w'.reverse

/-- `w'` is `w` moved into the past by the time `t`. -/
def Earlier (t : ℝ) (w w' : Word V) : Prop :=
  List.Forall₂ (fun e e' => e'.1 = e.1 ∧ ∀ x : Space, e'.2 (x - t • EuclideanSpace.single 3 1) = e.2 x) w w'

/-- `∑ c̄ᵢ dⱼ G(w'ᵢ uⱼ)`. If `w'ᵢ` are reflected words this is an inner product. -/
def form (G : Points V) {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (w' : Fin n → Word V) (u : Fin m → Word V) : ℂ :=
  ∑ i, ∑ j, conj (c i) * d j * value G (w' i ++ u j)

/-- The quaternion `y₃ - i (y₀σ₀ + y₁σ₁ + y₂σ₂)`. For unitary `A`, `B` the rotation `(A,B)` is `quaternion y ↦ A (quaternion y) Bᵀ`. -/
def quaternion (y : Space) : Matrix (Fin 2) (Fin 2) ℂ :=
  (y 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - I • ∑ i : Fin 3, (y i.castSucc : ℂ) • pauli i

/-- The properties of the Euclidean correlations from which the theory is reconstructed. -/
structure Euclidean (o : Ops V) (G : Points V) : Prop where
  empty : ∀ y v, G 0 y v = 1
  /-- Smooth functions at different points (Steps 16 and 17). -/
  smooth : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}
  /-- Statistics: neighbours can be exchanged. -/
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = v i →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = G k y v
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = -v i → o.par (v j) = -v j →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = -G k y v
  /-- Translations and `Spin(4)` (Step 17). -/
  translation : ∀ k (a : Space) y v, Function.Injective y → G k (fun j => y j + a) v = G k y v
  rotation : ∀ k (A B : SL2), A.val ∈ unitaryGroup (Fin 2) ℂ → B.val ∈ unitaryGroup (Fin 2) ℂ → ∀ y y' : Fin k → Space,
    Function.Injective y → (∀ j, quaternion (y' j) = A.val * quaternion (y j) * B.valᵀ) →
    ∀ v, G k y' (fun j => o.rot (A,B) (v j)) = G k y v
  /-- Reflection positivity (Step 18), reality, and a bound for large times. -/
  positive : ∀ n (c : Fin n → ℂ) (w w' : Fin n → Word V), (∀ i, Past (w i)) → (∀ i, Reflected o (w i) (w' i)) →
    0 ≤ (form G c c w' w).re
  real : ∀ w w', Decreasing w → Reflected o w w' → value G w' = conj (value G w)
  bounded : ∀ (w w' : Word V) (wt : ℝ → Word V), Past w → Reflected o w w' → (∀ t ≥ 0, Earlier t w (wt t)) →
    ∃ C : ℝ, ∀ t ≥ 0, ‖value G (w' ++ wt t)‖ ≤ C
  /-- The operations agree with each other up to labels whose field is zero. -/
  null_star : ∀ v, IsNull G v → IsNull G (o.star v)
  null_rot : ∀ g v, IsNull G v → IsNull G (o.rot g v)
  star_star : ∀ v, IsNull G (o.star (o.star v) - v)
  star_rot : ∀ A B A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))
  /-- Energy bounds (Step 20): a field near time zero between two vectors at the distance `ε` from it has a norm that grows at most like a power
  of `1/ε`. -/
  bound : ∀ v, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h →
    (∀ x ∈ tsupport h, |x 3| ≤ ε/2) → ∀ n m (c : Fin n → ℂ) (d : Fin m → ℂ) (w w' e : Fin n → Word V) (u u' e' : Fin m → Word V),
      (∀ i, Past (w i) ∧ Reflected o (w i) (w' i) ∧ ∃ l, Earlier ε (w i) l ∧ Reflected o l (e i)) →
      (∀ j, Past (u j) ∧ Reflected o (u j) (u' j) ∧ Earlier ε (u j) (e' j)) →
      ‖form G c d e fun j => (v,h) :: e' j‖ ≤ C / ε^N * s.sup (schwartzSeminormFamily ℂ Space ℂ) h *
        √(form G c c w' w).re * √(form G d d u' u).re

/-- `T` continues `G` to real time. -/
def Continues (T : Theory V) (G : Points V) : Prop :=
  ∀ k (v : Fin k → V) (y : Fin k → Space), (∀ i j, i < j → y j 3 < y i 3) → T.continued v (euclidean y) = G k y v

/-- **R1. Reconstruction.** Euclidean correlations with these properties belong to a theory in real time, and null labels have the field zero. -/
def Reconstruction : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), Euclidean o G →
    ∃ T : Theory V, Wightman o T ∧ Regular T ∧ Continues T G ∧ ∀ v, IsNull G v → ∀ f, T.field v f = 0

/-- **R1, derivatives.** If the label `∂ v` belongs to the derivative of the correlations in the direction `μ`, then its field is the derivative of the field.
The factor for `μ = 3` comes from the Euclidean time. -/
def Derivative : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Theory V), Euclidean o G → Wightman o T → Continues T G →
    ∀ (μ : Fin 4) (v dv : V), (∀ k (j : Fin k) (w : Fin k → V) y, Function.Injective y →
      HasDerivAt (fun t : ℝ => G k (Function.update y j (y j + t • EuclideanSpace.single μ 1)) (Function.update w j v))
        (G k y (Function.update w j dv)) 0) →
    ∀ f df : Test, (∀ x, df x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      T.field dv f = (if μ = 3 then I else -1 : ℂ) • T.field v df

/-- **R10. Boundary values for all Schwartz functions.** Let `W` be analytic in the tube, with at most polynomial growth on the lines of
`Paper.shifted`. If the boundary values exist for compact supports and are given by a multilinear functional that is continuous in
each argument, then they exist for all Schwartz functions, with integrable integrands. -/
def BoundaryValues : Prop :=
  ∀ (k : ℕ) (W : (Fin k → Fin 4 → ℂ) → ℂ) (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ), DifferentiableOn ℂ W (tube k) →
    (∃ (C : ℝ) (N : ℕ), ∀ ε > 0, ∀ x, ‖W (shifted ε x)‖ ≤ C * (1 + ‖x‖)^N * (ε + ε⁻¹)^N) →
    (∀ i h, Continuous fun f => L (Function.update h i f)) →
    (∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε => ∫ x : Fin k → Space, (∏ j, h j (x j)) * W (shifted ε x)) (𝓝[>] 0) (𝓝 (L h))) →
    ∀ h : Fin k → Test, (∀ ε > 0, Integrable fun x : Fin k → Space => (∏ j, h j (x j)) * W (shifted ε x)) ∧
      Tendsto (fun ε => ∫ x : Fin k → Space, (∏ j, h j (x j)) * W (shifted ε x)) (𝓝[>] 0) (𝓝 (L h))

/-! ## 3. The forward cone and the restriction to fewer labels -/

/-- **R3. Forward cone from the charges** (Step 19b). `U` is a unitary representation of the translations and `D` a dense invariant domain
on which the momentum is defined. If the anticommutator of two operators with their formal adjoints is `2 σ^μ P_μ`, as in
`Paper.Supersymmetry.algebra`, then the spectrum lies in the forward cone. Neither rotations nor boosts occur. -/
def ConeFromCharges : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : Space → H ≃ₗᵢ[ℂ] H) (D : Submodule ℂ H)
    (Q Qstar : Fin 2 → D →ₗ[ℂ] H),
    U 0 = .refl ℂ H → (∀ a b, U (a + b) = (U b).trans (U a)) → (∀ ψ, Continuous fun a => U a ψ) →
    Dense (D : Set H) → (∀ a, ∀ ψ ∈ D, U a ψ ∈ D) →
    (∀ μ, ∀ ψ ∈ D, DifferentiableAt ℝ (fun t : ℝ => U (t • EuclideanSpace.single μ 1) ψ) 0) →
    (∀ α β (ψ χ : D), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:H), -I • deriv (fun t : ℝ => U (t • EuclideanSpace.single μ 1) (χ:H)) 0⟫_ℂ) →
    ForwardCone U

/-- **R4. Restriction** (Step 20). `j` is a map of labels that respects the adjoint and the action of the group. Then the fields with labels in
the image of `j` are a theory on the closed subspace that they generate from the vacuum. Its domain is the span of their words. -/
def Restriction : Prop :=
  ∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (o : Ops V) (o' : Ops V') (j : V' →ₗ[ℂ] V)
    (T : Theory V), (∀ v, j (o'.star v) = o.star (j v)) → (∀ g v, j (o'.rot g v) = o.rot g (j v)) → Wightman o T →
    ∃ (T' : Theory V') (i : T'.H →ₗᵢ[ℂ] T.H), Wightman o' T' ∧ (T.Unique → T'.Unique) ∧ i T'.vacuum = T.vacuum ∧
      (∀ a A ψ, i (T'.poincare a A ψ) = T.poincare a A (i ψ)) ∧
      (∀ {k : ℕ} (v : Fin k → V') z, T'.continued v z = T.continued (fun n => j (v n)) z) ∧
      (∀ v f (ψ' : T'.domain) (ψ : T.domain), i ψ' = ψ → i (T'.field v f ψ') = T.field (j v) f ψ) ∧
      ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → T'.domain.map i.toLinearMap =
        Submodule.span ℂ {ψ : T.H | ∃ w : List (V' × Test), ψ = T.word (w.map fun e => (j e.1,e.2)) Ω}

/-! ## 4. The labels of the target -/

/-- `o` has the coefficients `Paper.covariance` and `Paper.conjugation`. -/
structure ForTarget (o : Ops (Field → ℂ)) : Prop where
  rot : ∀ A B, IsConj A B → ∀ l, o.rot (A,B) (Pi.single l 1) = fun m => covariance A l m
  star : ∀ l, o.star (Pi.single l 1) = fun m => conjugation l m

/-- Such operations exist. -/
def TargetOps : Prop := ∃ o, ForTarget o

/-- The theory with the fields of `Paper.Field`. -/
def Theory.toTarget (T : Theory (Field → ℂ)) : QuantumTheory where
  H := T.H
  vacuum := T.vacuum
  domain := T.domain
  field l := T.field (Pi.single l 1)
  poincare := T.poincare
  continued l := T.continued fun j => Pi.single (l j) 1

/-- The clauses above are those of the target. -/
def TargetWightman : Prop :=
  ∀ o, ForTarget o → ∀ T : Theory (Field → ℂ), Wightman o T → T.Unique →
    (∀ ρ σ α f, T.field (Pi.single (.strength ρ σ α) 1) f = -T.field (Pi.single (.strength σ ρ α) 1) f) → IsWightman T.toTarget

/-! ## 5. Interaction from Euclidean data (Step 22) -/

/-- The connected Euclidean two-point function of the bilinear and its adjoint. -/
def euclideanTwoPoint (T : QuantumTheory) (f g : Test) : ℂ :=
  T.schwinger ![.bilinear false,.bilinear true] (fun y => f (y 0) * g (y 1)) -
    T.schwinger ![.bilinear false] (fun y => f (y 0)) * T.schwinger ![.bilinear true] (fun y => g (y 0))

/-- Compact supports, that of `f` at later Euclidean times. -/
def Separated (f g : Test) : Prop :=
  HasCompactSupport f ∧ HasCompactSupport g ∧ ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, y 3 < x 3

/-- Along one sequence of scales `r → 0` the two-point function is `r² (log 1/r)⁻²` times a limit, and the limit is not zero for all pairs. -/
def LogarithmicTwoPoint (T : QuantumTheory) : Prop :=
  ∃ (r : ℕ → ℝ) (L : Test → Test → ℂ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ (∃ f g, Separated f g ∧ L f g ≠ 0) ∧
    ∀ (f g : Test) (f' g' : ℕ → Test), Separated f g → (∀ n x, f' n (r n • x) = f x) → (∀ n x, g' n (r n • x) = g x) →
      Tendsto (fun n => (((r n)⁻¹^2 * Real.log (r n)^2 : ℝ) : ℂ) * euclideanTwoPoint T (f' n) (g' n)) atTop (𝓝 (L f g))

/-- One Euclidean four-point function of fields `F λ` at decreasing times is not given by the two-point functions. -/
def WickDefect (T : QuantumTheory) : Prop :=
  ∃ (l : Fin 4 → Field) (f : Fin 4 → Test), (∀ j, (l j).fermionic) ∧ (∀ i j, i < j → Separated (f i) (f j)) ∧
    let v := fun {k : ℕ} (s : Fin k → Fin 4) => T.schwinger (l ∘ s) fun y => ∏ j, f (s j) (y j)
    v ![0,1,2,3] ≠ v ![0,1] * v ![2,3] - v ![0,2] * v ![1,3] + v ![0,3] * v ![1,2]

/-- **R6. Interaction.** The two Euclidean facts imply the property `Paper.Interacting`. -/
def InteractionFromEuclidean : Prop :=
  ∀ T : QuantumTheory, IsWightman T → LogarithmicTwoPoint T → WickDefect T → Interacting T

/-! ## 6. One sequence (Steps 14 and 15) -/

/-- The configurations with decreasing times. -/
def ordered (k : ℕ) : Set (Fin k → Space) := {y | ∀ i j, i < j → y j 3 < y i 3}

/-- **R9. One sequence.** `m` counts the periods and `n` the cutoffs. First the cutoff is removed at a fixed period, then the period goes to
infinity. The correlations are bounded by Schwartz seminorms, uniformly for large `m` and then large `n`. Then one cutoff `n m` for each period gives
the same limits for all test functions of `Paper.TimeOrdered`. A period that is too small for a test function does not matter for it. -/
def OneSequence : Prop :=
  ∀ (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (S : ℕ → ∀ k, (Fin k → Field) → 𝓢(Fin k → Space, ℂ) → ℂ) (S' : ∀ k, (Fin k → Field) → 𝓢(Fin k → Space, ℂ) → ℂ),
    (∀ m, Tendsto (a m) atTop (𝓝 0)) → (∀ m, Tendsto (β m) atTop atTop) →
    (∀ R : ℝ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, R ≤ (N m n : ℝ) * a m n) →
    (∀ k l f, TimeOrdered f → ∀ᶠ m in atTop,
      Tendsto (fun n => latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f) atTop (𝓝 (S m k l f))) →
    (∀ k l f, TimeOrdered f → Tendsto (fun m => S m k l f) atTop (𝓝 (S' k l f))) →
    (∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (C : ℝ) (s : Finset (ℕ × ℕ)),
      ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
        ‖latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f) →
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun m => a m (n m)) atTop (𝓝 0) ∧ Tendsto (fun m => β m (n m)) atTop atTop ∧
      Tendsto (fun m => (N m (n m) : ℝ) * a m (n m)) atTop atTop ∧
      ∀ k l f, TimeOrdered f →
        Tendsto (fun m => latticeCorrelation (N := N m (n m)) (a m (n m)) (β m (n m)) c (Z m (n m)) l f) atTop (𝓝 (S' k l f))

end
end TargetReconstruction
