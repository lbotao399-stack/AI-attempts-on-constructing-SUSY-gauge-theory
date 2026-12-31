import TargetReconstruction.Statements.ChargeExtension

/-!
# The charges from one identity for the average: statements

`Inputs.charges` asks for charges `Q`, `Qstar` in almost every sector, with their adjoints, their graded commutators with the fields and their covariance. These four
clauses follow from two statements without operators, about the Euclidean correlations of the average (`WardLaws`):

* the signed sum over the fields, each once replaced by its variation, vanishes (`ward`);
* the variation of labels is covariant under rotations (`rotation`).

`WardInputs` is `Inputs` with `WardLaws` and `SectorCurrents` in place of `charges`, and without the datum `δstar`. `InputsFromWard` says that it gives `Inputs`, with the same data.
This is less to prove for Steps 27 to 29 and not less physics: `ward` contains the vacuum energy zero.

`SectorWard` is the closed statement in the middle. It speaks of a theory and its sectors, for all labels in `V`, and gives the hypothesis `WordCharges` of `ChargeExtension`.

Why it holds. Write `D w` for the varied word (`Theory.vary`) and `P` for the projection, in the theory `T` of the average, on the vectors that are invariant under all translations `a : Space`, in
the four directions. Such a vector is invariant under the Lorentz group too, so it is even. Hence `P (w Ω) = 0` for odd `w`, and `P ((D w) Ω) = 0` for even `w`, since `δ` is odd. Let `w` be odd. Apply `ward`
to the word `(D w)† (τ a w)`, where `τ a` is the translation by `a`, and take the mean over all `a : Space`. The mean ergodic theorem gives `‖P ((D w) Ω)‖² = - ⟪(D ((D w)†))† Ω, P (w Ω)⟫ = 0`. So `(D w) Ω` is
orthogonal to all invariant vectors. By `Decomposes.part` the expectation of `D w` vanishes in almost every sector, first for countably many words, then by continuity for all. Hence `⟪u Ω, (D w) Ω⟫` depends only
on the vector `w Ω`, and `Q (w Ω) = (D w) Ω` defines the charge.

This file has definitions only.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The variation of labels that belongs to the adjoint charge. If `Q φ(v) - φ(par v) Q = φ(D v)`, then `Qstar φ(v) - φ(par v) Qstar = φ(D' v)` with this `D'`.
The sign comes from the exchange of the two terms of the commutator. -/
def Ops.adjointVariation (o : Ops V) (D : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := -(o.star.comp (D.comp (o.star.comp o.par)))

/-- **The varied word**, applied to `ψ`: the sum over the fields of `w`, each once replaced by its variation. An odd operator passes the fields to the left of it, which gives
`o.par` there. If the charge annihilates `ψ`, this is the charge applied to `T.word w ψ`. -/
def Theory.vary (T : Theory V) (o : Ops V) (D : V →ₗ[ℂ] V) : List (V × Test) → T.domain → T.domain
  | [], _ => 0
  | e :: w, ψ => T.field (D e.1) e.2 (T.word w ψ) + T.field (o.par e.1) e.2 (T.vary o D w ψ)

/-- **The Ward identity and the covariance of the variations**, for the Euclidean correlations of the average, at different points. No charge, no sector and no real time occur. -/
structure WardLaws (o : Ops V) (G : Points V) (δ : Fin 2 → V →ₗ[ℂ] V) : Prop where
  /-- The sum of the fluxes of `S_α` around all fields is the flux through a large surface, and this tends to zero (Steps 27 (a), 28 and 30 (a), *paper*). It holds for all labels in `V`.

  It contains two facts. (1) The vacuum energy is zero, `e = 0`. The flux of `S` around `S*` is a label plus the number `e`. `V` has no label for a number, so for `e ≠ 0` the sum over the labels
  alone is not zero. (2) The flux decays at infinity beside any fields, so the charge annihilates the vacuum.

  It implies that `δ` maps null labels to null labels: put a null label `v` in the place `i`. All terms but one vanish, since `o.par v` is null too (`Euclidean.null_rot`), and the term that is left is
  the correlation with `δ α v`. So `V` can be taken modulo null labels. -/
  ward : ∀ α k (u : Fin k → V) y, Function.Injective y →
    ∑ i, G k y (fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n) = 0
  /-- `δ` is a spinor under `Spin(4)`: the index `α` turns with the first factor (Steps 26 (b) and 29, *paper*). The equation is for unitary matrices, as in `Euclidean.rotation`.
  It extends to the Lorentz group since `o.rot` is polynomial. -/
  rotation : ∀ A B : SL2, A.val ∈ unitaryGroup (Fin 2) ℂ → B.val ∈ unitaryGroup (Fin 2) ℂ → ∀ α v,
    IsNull G (o.rot (A,B) (δ α v) - ∑ β, (A⁻¹).val α β • δ β (o.rot (A,B) v))

/-- **What Step 28 still has to supply in a sector** (*paper*): the clauses `charge` and `inside` of `Charges`, with the varied word in place of the charge. They are for words applied to the vacuum, with
labels of the target. For all smooth vectors `charge` is false: the norm of `S⁰(h R) Ω` grows with `R`. -/
structure SectorCurrents (o : Ops V) (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) : Prop where
  /-- The integrals of `S⁰` converge to the variation in matrix elements between two words. -/
  charge : ∀ α h, IsChargeSequence h → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → ∀ ψ ∈ T.words (Set.range j), ∀ w : List (V × Test), (∀ e ∈ w, e.1 ∈ Set.range j) →
    Tendsto (fun R => ⟪(ψ:T.H), T.field (j (current z y 3 (Fin.castAdd 2 α))) (h R) (T.word w Ω)⟫_ℂ) atTop (𝓝 ⟪(ψ:T.H), T.vary o (δ α) w Ω⟫_ℂ)
  /-- The varied words lie in the closed subspace of the fields of the target, for the charge and for its adjoint. -/
  inside : ∀ α, ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → ∀ w : List (V × Test), (∀ e ∈ w, e.1 ∈ Set.range j) → ∀ s > 0,
    (∃ χ ∈ T.words (Set.range j), ‖(T.vary o (δ α) w Ω : T.H) - χ‖ < s) ∧
      ∃ χ ∈ T.words (Set.range j), ‖(T.vary o (o.adjointVariation (δ α)) w Ω : T.H) - χ‖ < s

/-- **Charges in the sectors from the Ward identity of the average** (Steps 21 (b) and 28).

Hypotheses: `Wightman`, `Regular` and `Decomposes` from `Reconstruction` and `Sectors`; the two clauses of `WardLaws` as statements about the fields of `T` in real time. The conclusion is for all labels.
On words applied to the vacuum the charges are the variations of the words, so they are unique there. -/
def SectorWard : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (hT : Wightman o T), Regular T →
    (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
    ∀ δ : Fin 2 → V →ₗ[ℂ] V,
      (∀ α w (Ω : T.domain), (Ω:T.H) = T.vacuum → ⟪T.vacuum, T.vary o (δ α) w Ω⟫_ℂ = 0) →
      (∀ A B, IsConj A B → ∀ α v f, T.field (o.rot (A,B) (δ α v)) f = ∑ β, (A⁻¹).val α β • T.field (δ β (o.rot (A,B) v)) f) →
      ∀ᵐ s ∂P, ∃ Q Qstar : Fin 2 → (F s).domain →ₗ[ℂ] (F s).H,
        WordCharges o (F s) δ (fun α => o.adjointVariation (δ α)) Q Qstar ∧
          ∀ α w (Ω : (F s).domain), (Ω:(F s).H) = (F s).vacuum →
            Q α ((F s).word w Ω) = (F s).vary o (δ α) w Ω ∧ Qstar α ((F s).word w Ω) = (F s).vary o (o.adjointVariation (δ α)) w Ω

/-- **Inputs with the Ward identity.** The fields are those of `Inputs`, with these changes: there is no `δstar`, `laws` is for `o.adjointVariation (δ α)`, and `ward` and `currents` take the place of
`charges`. -/
structure WardInputs where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Field → ℂ)
  j : (Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  G : Points V
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit G j c N a β Z
  euclidean : Euclidean o G
  labels : TargetLabels o o' j
  /-- The clause `algebra` now speaks of the variation that belongs to the adjoint charge. -/
  laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w
  /-- For the average, before the decomposition into sectors. -/
  ward : WardLaws o G δ
  /-- In almost every sector, as in `Inputs.charges`. -/
  currents : ∀ (T : Theory V) (hT : Wightman o T), Regular T → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ᵐ s ∂P, SectorCurrents o (F s) j δ z y
  /-- As in `Inputs`. -/
  interaction : ∀ (T : Theory V) (hT : Wightman o T), Regular T → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ᵐ s ∂P, LogarithmicTwoPoint ((F s).seen j) ∧ WickDefect ((F s).seen j)
attribute [instance] WardInputs.group WardInputs.module

/-- The field `charges` of `Inputs`, for the data of `X`. -/
def WardInputs.Charged (X : WardInputs) : Prop :=
  ∀ (T : Theory X.V) (hT : Wightman X.o T), Regular T → Continues T X.G → (∀ v, IsNull X.G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V), Decomposes X.o T hT P F →
      ∀ᵐ s ∂P, ∃ Q Qstar, Charges X.o (F s) X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y Q Qstar

/-- `Inputs` with the same data. -/
def WardInputs.toInputs (X : WardInputs) (h : X.Charged) : Inputs where
  V := X.V
  o := X.o
  o' := X.o'
  j := X.j
  d := X.d
  δ := X.δ
  δstar := fun α => X.o.adjointVariation (X.δ α)
  z := X.z
  y := X.y
  w := X.w
  G := X.G
  c := X.c
  N := X.N
  a := X.a
  β := X.β
  Z := X.Z
  countable := X.countable
  limit := X.limit
  euclidean := X.euclidean
  labels := X.labels
  laws := X.laws
  charges := h
  interaction := X.interaction

/-- **The inputs with the Ward identity give `Inputs`**, with the same data (`WardInputs.toInputs`). -/
def InputsFromWard : Prop := ∀ X : WardInputs, X.Charged

end
end TargetReconstruction
