import Recon.Stmt.Lorentz

/-!
# Nodes for `PoincareAction`

The Euclidean motions act on words at positive times as long as the times stay positive. Rotations and translations of space give unitary operators
at once. Translations in time and rotations in the planes `(x₀, x_k)` give local symmetric families of vectors. `LocalGroup` makes a one-parameter
unitary group of such a family. So we get the time translations and the boosts along one axis. The group law of `SL(2, ℂ)` then needs one relation between
the boosts and the rotations about another axis (`RankOne`). It is a relation in `SL(2, ℝ)`, and both sides solve the same differential equation.
`Assemble` gets the group from the decomposition `u a u'`. The spectrum follows from `EnergyPositive` and `ConeOfHalf`.
Source: Rotations §6, Theorem 3; Klein and Landau; Fröhlich, Osterwalder and Seiler. The order of the steps here is ours.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ## One-parameter groups -/

/-- A strongly continuous one-parameter group of unitary operators. -/
structure Flow (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  u : ℝ → H ≃ₗᵢ[ℂ] H
  add : ∀ s t v, u (s + t) v = u s (u t v)
  cont : ∀ v, Continuous fun t => u t v

/-- Formally `v i s = e^{-sK} v i`. The scalar product of `v i s` and `v j t` depends only on `s + t`. Then `K` generates a unitary group
`e^{itK}`, and `e^{itK} v i s` is holomorphic in `t + is`. -/
def LocalGroup : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ι : Type) (J : ι → Set ℝ) (v : ι → ℝ → H),
    (∀ i, IsOpen (J i) ∧ (J i).OrdConnected ∧ (0 : ℝ) ∈ J i) → Dense (Submodule.span ℂ {x | ∃ i, x = v i 0} : Set H) →
    (∀ i j, ∀ s ∈ J i, ∀ s' ∈ J i, ∀ t ∈ J j, ∀ t' ∈ J j, s + t = s' + t' → ⟪v i s, v j t⟫_ℂ = ⟪v i s', v j t'⟫_ℂ) →
    (∀ i, ∀ s ∈ J i, ContDiffOn ℝ ∞ (fun t => ⟪v i s, v i t⟫_ℂ) (J i)) →
    ∃ F : Flow H, ∀ i, DifferentiableOn ℂ (fun z : ℂ => F.u z.re (v i z.im)) {z | z.im ∈ J i}

/-! ## Euclidean motions of words -/

/-- `l'` is the word `l` after the rotation `(A, B)` and the translation by `y`. -/
def Rigid (o : Ops Label) (A B : SL2) (y : E4) (l l' : Wd Label) : Prop :=
  List.Forall₂ (fun p q => q.1 = o.rot (A, B) p.1 ∧ ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 (x' + y) = p.2 x) l l'

/-- The complex conjugate matrix. -/
def cj (A : SL2) : SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A

/-- A motion of all points does not change the correlation functions. On the left word acts the reflected motion. -/
def RigidGram (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (A B : SL2) (y : E4), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ →
    ∀ F F' L L', Positive F → Positive F' → Positive L → Positive L' → Rigid o (cj B) (cj A) (flip y) F F' → Rigid o A B y L L' →
      ⟪K.cls F', K.cls L'⟫_ℂ = ⟪K.cls F, K.cls L⟫_ℂ

/-- The vector of a moved word is a smooth function of the motion. -/
def OrbitSmooth (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (A B : ℝ × ℝ → SL2) (y : ℝ × ℝ → E4),
    (∀ i j, ContDiff ℝ ∞ fun p => (A p).1 i j) → (∀ i j, ContDiff ℝ ∞ fun p => (B p).1 i j) → ContDiff ℝ ∞ y →
    (∀ p, (A p).1 ∈ unitaryGroup (Fin 2) ℂ ∧ (B p).1 ∈ unitaryGroup (Fin 2) ℂ) →
    ∀ F (Fp : ℝ × ℝ → Wd Label), Positive F → (∀ p, Rigid o (A p) (B p) (y p) F (Fp p)) → ∀ p, Positive (Fp p) →
      (∀ᶠ q in 𝓝 p, Positive (Fp q)) ∧ ContDiffAt ℝ ∞ (fun q => K.cls (Fp q)) p

/-- It is continuous in the motion of space. -/
def OrbitCont (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) F, Positive F →
    ∀ Fp : SL2 × E4 → Wd Label, (∀ p : SL2 × E4, p.1.1 ∈ unitaryGroup (Fin 2) ℂ → Rigid o p.1 (cj p.1) p.2 F (Fp p)) →
      ContinuousOn (fun p => K.cls (Fp p)) {p | p.1.1 ∈ unitaryGroup (Fin 2) ℂ ∧ p.2 0 = 0}

/-! ## The pieces of the group -/

/-- The boost `diag(e^{t/2}, e^{-t/2})` along the third axis. -/
def aa (t : ℝ) : SL2 := ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-(t / 2)) : ℂ)], by
  rw [Matrix.det_fin_two_of, ← Complex.ofReal_mul, ← Real.exp_add]; simp⟩

/-- The rotation about the second axis. -/
def rr (φ : ℝ) : SL2 := ⟨!![(Real.cos (φ / 2) : ℂ), -(Real.sin (φ / 2) : ℂ); (Real.sin (φ / 2) : ℂ), (Real.cos (φ / 2) : ℂ)], by
  have h := Real.cos_sq_add_sin_sq (φ / 2)
  rw [Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, ← pow_two, ← pow_two]
  exact_mod_cast h⟩

/-- The point `(0, y)`. -/
def sp (y : Fin 3 → ℝ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons 0 y)

/-- The parameters that are reached from zero with positive words. -/
def reach (F : ℝ → Wd Label) : Set ℝ := {t | ∀ s ∈ Set.uIcc 0 t, Positive (F s)}

/-- Rotations `R` and translations `Y` of space, time translations `T`, and boosts `B` along the third axis, each given by the words. -/
structure Pieces {S : Schwinger Label} {o : Ops Label} (K : Space S o) where
  R : SL2 → K.H ≃ₗᵢ[ℂ] K.H
  Y : (Fin 3 → ℝ) → K.H ≃ₗᵢ[ℂ] K.H
  T : Flow K.H
  B : Flow K.H
  rot : ∀ A F F', A.1 ∈ unitaryGroup (Fin 2) ℂ → Positive F → Turned o A (cj A) F F' → R A (K.cls F) = K.cls F'
  space : ∀ y F F', Positive F → Moved (sp y) F F' → Y y (K.cls F) = K.cls F'
  time : ∀ F Ft, Positive F → (∀ t : ℝ, Moved (t • e0) F (Ft t)) →
    DifferentiableOn ℂ (fun z : ℂ => T.u z.re (K.cls (Ft z.im))) {z | z.im ∈ reach Ft}
  boosts : ∀ (C C' : ℝ → SL2) F Ft, (∀ t : ℝ, (C t).1 = boost 2 (t * I) ∧ (C' t).1 = (C t).1ᵀ) → Positive F →
    (∀ t, Turned o (C t) (C' t) F (Ft t)) → DifferentiableOn ℂ (fun z : ℂ => B.u z.re (K.cls (Ft z.im))) {z | z.im ∈ reach Ft}

/-- The pieces exist. -/
def PiecesExist (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop := ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ K : Space S o, Nonempty (Pieces K)

/-- The relations of the pieces that can be read off from words. -/
structure Laws {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : SL2 → H ≃ₗᵢ[ℂ] H) (Y : (Fin 3 → ℝ) → H ≃ₗᵢ[ℂ] H) (T B : Flow H) :
    Prop where
  R_mul : ∀ A C : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → C.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ v, R (A * C) v = R A (R C v)
  R_cont : ∀ v, ContinuousOn (fun A => R A v) {A | A.1 ∈ unitaryGroup (Fin 2) ℂ}
  Y_add : ∀ x y v, Y (x + y) v = Y x (Y y v)
  Y_cont : ∀ v, Continuous fun y => Y y v
  T_Y : ∀ t y v, T.u t (Y y v) = Y y (T.u t v)
  R_T : ∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ t v, R A (T.u t v) = T.u t (R A v)
  R_Y : ∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ y v, R A (Y y v) = Y (fun k => lorentz A (sp y) k.succ) (R A v)
  R_diag : ∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → (∀ t, A * aa t = aa t * A) → ∀ t v, R A (B.u t v) = B.u t (R A v)
  R_weyl : ∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → (∀ t, A * aa t = aa (-t) * A) → ∀ t v, R A (B.u t v) = B.u (-t) (R A v)
  B_Y : ∀ y, y 2 = 0 → ∀ t v, B.u t (Y y v) = Y y (B.u t v)

/-- The pieces have these relations. -/
def PieceLaws (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop := ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (P : Pieces K), Laws P.R P.Y P.T P.B

/-! ## Boosts and rotations: a relation in `SL(2, ℝ)` -/

/-- `S` consists of vectors `p 0` with their derivatives `p 1` under `R`, `p 2` under `B`, and `p 3` under the boosts along the first axis. It is
closed and moved by `R` and `B` as in the Lie algebra of `SL(2, ℝ)`. -/
structure SpinFrame {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R B : Flow H) (S : Submodule ℂ (Fin 4 → H)) : Prop where
  closed : IsClosed (S : Set (Fin 4 → H))
  dense : Dense {v : H | ∃ p ∈ S, v = p 0}
  derR : ∀ p ∈ S, HasDerivAt (fun t => R.u t (p 0)) (p 1) 0
  derB : ∀ p ∈ S, HasDerivAt (fun t => B.u t (p 0)) (p 2) 0
  movR : ∀ p ∈ S, ∀ t : ℝ, ![R.u t (p 0), R.u t (p 1), R.u t (Complex.cos t • p 2 - Complex.sin t • p 3), R.u t (Complex.cos t • p 3 + Complex.sin t • p 2)] ∈ S
  movB : ∀ p ∈ S, ∀ t : ℝ, ![B.u t (p 0), B.u t (Complex.cosh t • p 1 + Complex.sinh t • p 3), B.u t (p 2), B.u t (Complex.cosh t • p 3 + Complex.sinh t • p 1)] ∈ S

/-- A relation of the group holds for the operators. -/
def RankOne : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R B : Flow H) (S : Submodule ℂ (Fin 4 → H)), SpinFrame R B S →
    ∀ r s φ : ℝ, 0 < r → 0 < s → 0 ≤ φ → φ < Real.pi → ∃ α q β : ℝ, 0 ≤ q ∧ aa r * rr φ * aa s = rr α * aa q * rr β ∧
      ∀ v, B.u r (R.u φ (B.u s v)) = R.u α (B.u q (R.u β v))

/-- Words have all derivatives. A boost keeps the domain, because the vectors of boosted words are holomorphic in the parameter and the domain is closed. -/
def SpinFrameExists (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (P : Pieces K) (R : Flow K.H), (∀ t, R.u t = P.R (rr t)) → ∃ D, SpinFrame R P.B D

/-! ## Boosts and translations -/

/-- The same for the vectors `p 0`, with the derivatives `p 1` under the boosts `B`, `p 2` under the time translations `T` and `p 3` under the translations `Y`
along the axis of the boosts. -/
structure MotionFrame {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (B T Y : Flow H) (S : Submodule ℂ (Fin 4 → H)) : Prop where
  closed : IsClosed (S : Set (Fin 4 → H))
  dense : Dense {v : H | ∃ p ∈ S, v = p 0}
  derB : ∀ p ∈ S, HasDerivAt (fun t => B.u t (p 0)) (p 1) 0
  derT : ∀ p ∈ S, HasDerivAt (fun t => T.u t (p 0)) (p 2) 0
  derY : ∀ p ∈ S, HasDerivAt (fun t => Y.u t (p 0)) (p 3) 0
  movB : ∀ p ∈ S, ∀ t : ℝ, ![B.u t (p 0), B.u t (p 1), B.u t (Complex.cosh t • p 2 - Complex.sinh t • p 3), B.u t (Complex.cosh t • p 3 - Complex.sinh t • p 2)] ∈ S
  movT : ∀ p ∈ S, ∀ t : ℝ, ![T.u t (p 0), T.u t (p 1 + (t : ℂ) • p 3), T.u t (p 2), T.u t (p 3)] ∈ S
  movY : ∀ p ∈ S, ∀ t : ℝ, ![Y.u t (p 0), Y.u t (p 1 + (t : ℂ) • p 2), Y.u t (p 2), Y.u t (p 3)] ∈ S

/-- Boosts move the translations as they should. -/
def BoostTranslation : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (B T Y : Flow H) (S : Submodule ℂ (Fin 4 → H)), MotionFrame B T Y S →
    (∀ s t v, T.u s (Y.u t v) = Y.u t (T.u s v)) → ∀ t x v,
      B.u t (T.u x v) = T.u (Real.cosh t * x) (Y.u (Real.sinh t * x) (B.u t v)) ∧
      B.u t (Y.u x v) = T.u (Real.sinh t * x) (Y.u (Real.cosh t * x) (B.u t v))

/-- The same proof as `SpinFrameExists`. -/
def MotionFrameExists (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (P : Pieces K) (Y : Flow K.H), (∀ t, Y.u t = P.Y (Pi.single 2 t)) → ∃ D, MotionFrame P.B P.T Y D

/-! ## The group -/

/-- Each element of `SL(2, ℂ)` is `u a u'` with `u`, `u'` unitary and `a` a boost along the third axis. -/
def KAK : Prop :=
  ∀ A : SL2, ∃ (u u' : SL2) (q : ℝ), u.1 ∈ unitaryGroup (Fin 2) ℂ ∧ u'.1 ∈ unitaryGroup (Fin 2) ℂ ∧ 0 ≤ q ∧ A = u * aa q * u'

/-- Each axis is turned to the third one by a rotation. -/
def AxisTurn : Prop :=
  ∀ k : Fin 3, ∃ u : SL2, u.1 ∈ unitaryGroup (Fin 2) ℂ ∧ ∀ z : ℂ, boost k z = u.1 * boost 2 z * (u⁻¹).1

/-- The relations are enough for a representation, by the decomposition `KAK`. -/
def Assemble : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : SL2 → H ≃ₗᵢ[ℂ] H) (B : Flow H),
    (∀ A C : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → C.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ v, R (A * C) v = R A (R C v)) →
    (∀ v, ContinuousOn (fun A => R A v) {A | A.1 ∈ unitaryGroup (Fin 2) ℂ}) →
    (∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → (∀ t, A * aa t = aa t * A) → ∀ t v, R A (B.u t v) = B.u t (R A v)) →
    (∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → (∀ t, A * aa t = aa (-t) * A) → ∀ t v, R A (B.u t v) = B.u (-t) (R A v)) →
    (∀ r s φ : ℝ, 0 < r → 0 < s → 0 ≤ φ → φ < Real.pi → ∃ α q β : ℝ, 0 ≤ q ∧ aa r * rr φ * aa s = rr α * aa q * rr β ∧
      ∀ v, B.u r (R (rr φ) (B.u s v)) = R (rr α) (B.u q (R (rr β) v))) →
    ∃ L : SL2 →* (H ≃ₗᵢ[ℂ] H), (∀ v, Continuous fun A => L A v) ∧ (∀ A : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ → L A = R A) ∧ ∀ t, L (aa t) = B.u t

end Recon
