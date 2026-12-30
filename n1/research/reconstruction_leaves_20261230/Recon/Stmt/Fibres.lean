import LatticeDag.SectorNodes

/-!
# Nodes for `SectorFibres`

No measurable family of Hilbert spaces is chosen. For a word `l` the function `E ↦ ⟪Ω, R E (l Ω)⟫` is a measure on the labels. Its average over a cell `E` of positive measure has
all properties of a vacuum expectation value, with constants that do not depend on `E` (`CellState`). The cells of a countable partition shrink to a point, the averages converge
almost everywhere to the density (`CellLimit`), and the properties pass to the limit (`StatesExist`). A functional with these properties is the vacuum expectation value of a sector
(`StateSector`): the Hilbert space is the completion of the combinations of words.
Source: Schedule sectors, Theorem 3 (4) and (a). The pointwise construction replaces the direct integral.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon

variable (T : Theory)

/-- A value for each word of labels and test functions. -/
abbrev Values := List (T.L × Test) → ℂ

/-- Linear in each letter, and bounded by seminorms that depend only on the labels. -/
structure Regular (K : List T.L → ℝ) (m : List T.L → Finset (ℕ × ℕ)) (ν : Values T) : Prop where
  add_label : ∀ l l' V V' h, ν (l ++ (V + V', h) :: l') = ν (l ++ (V, h) :: l') + ν (l ++ (V', h) :: l')
  smul_label : ∀ l l' (c : ℂ) V h, ν (l ++ (c • V, h) :: l') = c * ν (l ++ (V, h) :: l')
  add_test : ∀ l l' V h h', ν (l ++ (V, h + h') :: l') = ν (l ++ (V, h) :: l') + ν (l ++ (V, h') :: l')
  smul_test : ∀ l l' V (c : ℂ) h, ν (l ++ (V, c • h) :: l') = c * ν (l ++ (V, h) :: l')
  bound : ∀ l, ‖ν l‖ ≤ K (l.map Prod.fst) * (l.map fun p => (m (l.map Prod.fst)).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod

/-- `ν` is the family of densities of the measures `⟪Ω, R E (l Ω)⟫`. -/
def IsDensity {T : Theory} (C : Central T) (ν : C.Λ → Values T) : Prop :=
  (∃ K m, ∀ a, Regular T K m (ν a)) ∧ ∀ l, Integrable (fun a => ν a l) C.μ ∧
    ∀ E, MeasurableSet E → ∫ a in E, ν a l ∂C.μ = ⟪(T.Ω : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ

variable {T}

/-- The scalar product of combinations of words that `ν` gives. -/
def pair (ν : Values T) (Y X : Combo T) : ℂ := X.sum fun l c => Y.sum fun l' c' => conj c' * c * ν (adj T l' ++ l)

/-- The momentum of a word, by the rule for products. -/
def momWord (μ : Fin 4) : List (T.L × Test) → Combo T
  | [] => 0
  | p :: l => op p.1 p.2 (momWord μ l) + Finsupp.single ((p.1, -(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} p.2) :: l) 1

/-- The momentum of a combination of words. -/
def mom (μ : Fin 4) : Combo T →ₗ[ℂ] Combo T := Finsupp.linearCombination ℂ (momWord μ)

/-- `(1 + H)ᵏ` on combinations of words. -/
def en (k : ℕ) : Module.End ℂ (Combo T) := (1 + mom 0) ^ k

/-- A Lorentz map on combinations of words. -/
def turnC (A : SL2) : Combo T →ₗ[ℂ] Combo T := Finsupp.lmapDomain ℂ ℂ (turn T A)

/-- The square of the norm that `ν` gives. -/
def sq (ν : Values T) (X : Combo T) : ℝ := (pair ν X X).re

/-- The properties of a vacuum expectation value, for one `ν`. The constants `N`, `c`, `s` of the energy bounds are given. -/
structure State (N : T.L → ℕ) (c : T.L → ℕ → ℝ) (s : T.L → ℕ → Finset (ℕ × ℕ)) (ν : Values T) : Prop where
  regular : ∃ K m, Regular T K m ν
  one : ν [] = 1
  symm : ∀ X Y, pair ν Y X = conj (pair ν X Y)
  pos : ∀ X, 0 ≤ sq ν X
  star : ∀ V h X Y, pair ν Y (op V h X) = pair ν (op (T.star V) (Deriv.cj h) Y) X
  der : ∀ V μ h X Y, pair ν Y (op (T.der μ V) h X) =
    (if μ = 0 then -I else -1) * pair ν Y (op V (∂_{EuclideanSpace.single μ (1 : ℝ)} h) X)
  trans : ∀ x X Y, pair ν (shift T x Y) (shift T x X) = pair ν Y X
  lor : ∀ A X Y, pair ν (turnC A Y) (turnC A X) = pair ν Y X
  mono : ∀ X, sq ν X ≤ sq ν (en 1 X)
  momentum : ∀ μ X, sq ν (mom μ X) ≤ sq ν (en 1 X)
  bound : ∀ V k h X, sq ν (en k (op V h X)) ≤ (c V k * (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h) ^ 2 * sq ν (en (k + N V) X)

/-! ## Densities that are states -/

/-- Pure measure theory: cells that shrink to a point; the averages of a bounded additive set function converge almost everywhere to its density. -/
def CellLimit : Prop :=
  ∀ (Λ : Type) [MeasurableSpace Λ] [StandardBorelSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ], ∃ P : ℕ → Λ → Set Λ,
    (∀ n a, MeasurableSet (P n a)) ∧ (∀ᵐ a ∂μ, ∀ n, μ (P n a) ≠ 0) ∧
    ∀ (c : Set Λ → ℂ) (B : ℝ), (∀ E, MeasurableSet E → ‖c E‖ ≤ B * (μ E).toReal) →
      (∀ E : ℕ → Set Λ, (∀ n, MeasurableSet (E n)) → Pairwise (Function.onFun Disjoint E) → HasSum (fun n => c (E n)) (c (⋃ n, E n))) →
      ∃ g : Λ → ℂ, Integrable g μ ∧ (∀ E, MeasurableSet E → ∫ a in E, g a ∂μ = c E) ∧
        ∀ᵐ a ∂μ, Tendsto (fun n => c (P n a) / ((μ (P n a)).toReal : ℂ)) atTop (𝓝 (g a))

/-- The averaged vacuum expectation value over the vacua in `E`. -/
def cell {T : Theory} (C : Central T) (E : Set C.Λ) : Values T :=
  fun l => ⟪(T.Ω : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ / ((C.μ E).toReal : ℂ)

/-- The momentum is bounded by the energy. -/
def MomentumBound : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ μ (v : U.smooth), ‖(U.P μ v : H)‖ ≤ ‖(U.energy 1 v : H)‖

/-- Every cell of positive measure gives a state, with the same constants. No limit, no null set. -/
def CellState : Prop :=
  ∀ T : Theory, Fields T → Relativity T → ∀ C : Central T,
    (∀ E, MeasurableSet E → ∀ A (v : T.U.smooth), C.R E (T.U.lor A v) = T.U.lor A (C.R E v)) →
    ∃ K m N c s, (∀ V k, 0 ≤ c V k) ∧ ∀ E, MeasurableSet E → C.μ E ≠ 0 → Regular T K m (cell C E) ∧ State N c s (cell C E)

/-- Densities that are states almost everywhere. -/
def StatesExist : Prop :=
  ∀ T : Theory, Fields T → Relativity T → ∀ C : Central T,
    (∀ E, MeasurableSet E → ∀ A (v : T.U.smooth), C.R E (T.U.lor A v) = T.U.lor A (C.R E v)) →
    ∃ N c s, (∀ V k, 0 ≤ c V k) ∧ ∃ ν : C.Λ → Values T, IsDensity C ν ∧ ∀ᵐ a ∂C.μ, State N c s (ν a)

/-! ## One state -/

/-- A state is the vacuum expectation value of a sector. No measure. -/
def StateSector : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → ∀ N c s (ν : Values T), (∀ V k, 0 ≤ c V k) → State N c s ν →
    ∃ F : Sector T, NormFields F.theory ∧ (∀ l, vev F.theory l = ν l) ∧
      (∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj → (∀ x, h' (lorentz A x) = h x) →
        ∀ v : F.U.smooth, F.U.lor A (F.field V h v) = (F.field (T.rot (A, A') V) h' ⟨F.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : F.H)) ∧
      ∀ V k h w, ‖(F.U.energy k (F.field V h w) : F.H)‖ ≤ c V k * (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(F.U.energy (k + N V) w : F.H)‖

/-! ## Parts of `StateSector` -/

/-- No fields. An operator with energy bounds on a dense space of smooth vectors extends to all smooth vectors, with the same bounds. -/
def CoreExtend : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (W : Submodule ℂ U.smooth),
    LocalCore.Stable U W → LocalCore.Total U W → (∀ μ, ∀ w ∈ W, U.P μ w ∈ W) → (∀ w ∈ W, ‖(w : H)‖ ≤ ‖(U.energy 1 w : H)‖) →
    (∀ μ, ∀ w ∈ W, ‖(U.P μ w : H)‖ ≤ ‖(U.energy 1 w : H)‖) → ∀ (A : W →ₗ[ℂ] U.smooth) (N : ℕ) (c : ℕ → ℝ), (∀ w, A w ∈ W) →
    (∀ k, 0 ≤ c k) → (∀ k w, ‖(U.energy k (A w) : H)‖ ≤ c k * ‖(U.energy (k + N) (w : U.smooth) : H)‖) →
    ∃ B : Module.End ℂ U.smooth, (∀ w : W, B w = A w) ∧ ∀ k v, ‖(U.energy k (B v) : H)‖ ≤ c k * ‖(U.energy (k + N) v : H)‖

/-- The space of a state, with the representation of the Poincaré group. The momentum of a word is the word of `mom`. -/
def StateSpace : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → ∀ N c s (ν : Values T), (∀ V k, 0 ≤ c V k) → State N c s ν →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : PoincareRep H) (j : Combo T →ₗ[ℂ] U.smooth),
      (∀ X Y, ⟪(j Y : H), (j X : H)⟫_ℂ = pair ν Y X) ∧ LocalCore.Total U (LinearMap.range j) ∧
      (∀ x X, (j (shift T x X) : H) = U.trans x (j X)) ∧ (∀ A X, (j (turnC A X) : H) = U.lor A (j X)) ∧ ∀ μ X, j (mom μ X) = U.P μ (j X)

/-! ## Parts of `StateSpace` -/

/-- The word map in a Hilbert space with the scalar product of `ν`. -/
def Reads {T : Theory} (ν : Values T) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : Combo T →ₗ[ℂ] H) : Prop :=
  DenseRange r ∧ ∀ X Y, ⟪r Y, r X⟫_ℂ = pair ν Y X

/-- Cut 1, algebra: the completion and the two unitary groups. No continuity. -/
def StateGroup : Prop :=
  ∀ (T : Theory) N c s (ν : Values T), State N c s ν →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (r : Combo T →ₗ[ℂ] H)
      (tra : E4 → H ≃ₗᵢ[ℂ] H) (lor : SL2 →* (H ≃ₗᵢ[ℂ] H)), Reads ν r ∧ (∀ x X, r (shift T x X) = tra x (r X)) ∧ (∀ A X, r (turnC A X) = lor A (r X)) ∧
      (∀ x y v, tra (x + y) v = tra x (tra y v)) ∧ ∀ A x v, lor A (tra x v) = tra (lorentz A x) (lor A v)

/-- Cut 2: the orbits of words under translations are smooth, and `mom` is the generator. Only `Regular` is used. -/
def WordOrbit : Prop :=
  ∀ (T : Theory) K m (ν : Values T), Regular T K m ν →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (r : Combo T →ₗ[ℂ] H), Reads ν r → ∀ X,
      ContDiff ℝ ∞ (fun x => r (shift T x X)) ∧
      ∀ μ, pc μ • fderiv ℝ (fun x => r (shift T x X)) 0 (EuclideanSpace.single μ 1) = r (mom μ X)

/-- Cut 3: words are continuous in the Lorentz map. -/
def WordTurn : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → ∀ K m (ν : Values T), Regular T K m ν →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (r : Combo T →ₗ[ℂ] H), Reads ν r → ∀ X,
      Continuous fun A : SL2 => r (turnC A X)

/-! ## Parts of `StateSector`, on the space of the state -/

/-- The five clauses of `StateSpace`. -/
structure IsSpace {T : Theory} (ν : Values T) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)
    (j : Combo T →ₗ[ℂ] U.smooth) : Prop where
  inner : ∀ X Y, ⟪(j Y : H), (j X : H)⟫_ℂ = Recon.pair ν Y X
  total : LocalCore.Total U (LinearMap.range j)
  trans : ∀ x X, (j (shift T x X) : H) = U.trans x (j X)
  lor : ∀ A X, (j (turnC A X) : H) = U.lor A (j X)
  mom : ∀ μ X, j (mom μ X) = U.P μ (j X)

/-- Fields on the space of a state: the word rule and the bounds. -/
structure IsField {T : Theory} (N : T.L → ℕ) (c : T.L → ℕ → ℝ) (s : T.L → ℕ → Finset (ℕ × ℕ)) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : PoincareRep H) (j : Combo T →ₗ[ℂ] U.smooth) (φ : T.L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth) : Prop where
  word : ∀ V h X, φ V h (j X) = j (op V h X)
  bound : ∀ V k h w, ‖(U.energy k (φ V h w) : H)‖ ≤ c V k * (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(U.energy (k + N V) w : H)‖

/-- Cut 1 of `StateSector`: the fields exist. From `CoreExtend`. -/
def StateField : Prop :=
  ∀ (T : Theory) N c s (ν : Values T), (∀ V k, 0 ≤ c V k) → State N c s ν →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (j : Combo T →ₗ[ℂ] U.smooth), IsSpace ν U j →
      ∃ φ, IsField N c s U j φ

/-- Cut 2: words with compactly supported test functions are enough. -/
def WordsDense : Prop :=
  ∀ (T : Theory) K m (ν : Values T), Regular T K m ν →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (j : Combo T →ₗ[ℂ] U.smooth), IsSpace ν U j →
      LocalCore.Total U ((cpt T).map j)

/-- Cut 3: the laws of the fields on all smooth vectors, by density in the first argument. -/
def FieldRules : Prop :=
  ∀ (T : Theory) N c s (ν : Values T), State N c s ν →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (j : Combo T →ₗ[ℂ] U.smooth), IsSpace ν U j →
      ∀ φ, IsField N c s U j φ →
      (∀ V h (v w : U.smooth), ⟪(w : H), (φ V h v : H)⟫_ℂ = ⟪(φ (T.star V) (Deriv.cj h) w : H), (v : H)⟫_ℂ) ∧
      (∀ V μ h, φ (T.der μ V) h = (if μ = 0 then -I else -1) • φ V (∂_{EuclideanSpace.single μ (1 : ℝ)} h)) ∧
      (∀ V y h (v : U.smooth), U.trans y (φ V h v) = (φ V (Deriv.tr y h) ⟨U.trans y v, PoincareRep.trans_mem v.2 y⟩ : H)) ∧
      ∀ V A h (v : U.smooth), U.lor A (φ V h v) =
        (φ (T.rot (A, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) V) (GoT.pb A h) ⟨U.lor A v, PoincareRep.lor_mem v.2 A⟩ : H)

end Recon
