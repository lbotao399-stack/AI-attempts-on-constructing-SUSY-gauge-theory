import LatticeDag.Split.Charges.WardLeaves
import LatticeDag.Split.Charges.Total
import LatticeDag.Witness.Root
import WardProof.StressOrdinary

/-!
# Who supplies the charges `Q`, `Q̄` and the numbers `a, r, r̄`

`P.limit s` is a free datum, so a leaf cannot say that its operators `Q`, `Q̄` are the charges, unless somebody chooses them. As for `Chosen` and `Named`
the choice is made once: `Supplied P` says that `P.limit s` has charges and numbers that fit, **if there are any**. `exists_supplied` proves that
this choice is possible together with `Chosen` and `Named`. After that the leaves are existence statements.

`ChargeAction` follows then from the total variation of the words (a leaf in the terms of the notes), the reflection of the current, and
one closed statement about operators, `ChargesFromLabels`.
OA is `n1/research/overlap_adjoint_20261205`.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Action

open LatticeDag.Xi LatticeDag.FieldNodes

/-! ## The choice -/

/-- `T` with other charges. -/
def withQ (T : Theory) (Q Qb : Fin 2 → Module.End ℂ T.U.smooth) : Theory := { T with Q := Q, Qb := Qb }

/-- `T` with other numbers. -/
def withNumbers (T : Theory) (a : ℝ) (r rb : ℂ) : Theory := { T with a := a, r := r, rb := rb }

/-- **Choice, not a theorem.** `P.limit s` has numbers and charges that fit, if there are any. -/
structure Supplied (P : Programme) : Prop where
  numbers : ∀ s, (∃ a r rb, Charges.CurrentVariationsT (withNumbers (P.limit s).T a r rb)) → Charges.CurrentVariationsT (P.limit s).T
  charges : ∀ s, (∃ Q Qb, Charges.ChargeActionT (withQ (P.limit s).T Q Qb)) → Charges.ChargeActionT (P.limit s).T

/-- `M` with other charges and numbers. -/
def withBoth (M : Mixture) (Q Qb : Fin 2 → Module.End ℂ M.T.U.smooth) (a : ℝ) (r rb : ℂ) : Mixture :=
  ⟨withNumbers (withQ M.T Q Qb) a r rb, M.read, M.W⟩

theorem built_with {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (b : Built S G o M) (Q Qb a r rb) : Built S G o (withBoth M Q Qb a r rb) :=
  { euclidean := b.euclidean, value := b.value, continues := b.continues, onto := b.onto, dim := b.dim, ker := b.ker, star := b.star
    rot := b.rot, der := b.der
    spaces := ⟨b.spaces.dim_mono, b.spaces.dim_finite, b.spaces.dim_top, b.spaces.der_dim, b.spaces.star_dim⟩
    rotations := ⟨b.rotations.rot_dim, b.rotations.rot_poly⟩
    fields := { b.fields with }, relativity := { b.relativity with }, locality := { b.locality with } }

/-- **The choice is possible**, for every programme with `Chosen` and `Named`; only the charges and the numbers of the limit theories change. -/
theorem exists_supplied (P : Programme) (E : Euclid P) (n : Names) (built : ∀ s, ∃ M, Built s.S (E.G s) (E.o s) M) (ch : Chosen P E) (na : Named P n) :
    ∃ l : Selection P.R → Mixture, (∀ s, ∃ Q Qb a r rb, l s = withBoth (P.limit s) Q Qb a r rb) ∧
      Chosen ⟨P.tr, P.R, l⟩ ⟨E.o, E.G⟩ ∧ Named ⟨P.tr, P.R, l⟩ n ∧ Supplied ⟨P.tr, P.R, l⟩ := by
  classical
  have key (s) : ∃ Q Qb a r rb,
      ((∃ a r rb, Charges.CurrentVariationsT (withNumbers (P.limit s).T a r rb)) → Charges.CurrentVariationsT (withBoth (P.limit s) Q Qb a r rb).T) ∧
      ((∃ Q Qb, Charges.ChargeActionT (withQ (P.limit s).T Q Qb)) → Charges.ChargeActionT (withBoth (P.limit s) Q Qb a r rb).T) := by
    by_cases h1 : ∃ a r rb, Charges.CurrentVariationsT (withNumbers (P.limit s).T a r rb)
    · obtain ⟨a, r, rb, h⟩ := h1
      by_cases h2 : ∃ Q Qb, Charges.ChargeActionT (withQ (P.limit s).T Q Qb)
      · obtain ⟨Q, Qb, h'⟩ := h2
        exact ⟨Q, Qb, a, r, rb, fun _ => { h with }, fun _ => ⟨h'.star, h'.vacuum, h'.variation⟩⟩
      · exact ⟨0, 0, a, r, rb, fun _ => { h with }, fun q => absurd q h2⟩
    · by_cases h2 : ∃ Q Qb, Charges.ChargeActionT (withQ (P.limit s).T Q Qb)
      · obtain ⟨Q, Qb, h'⟩ := h2
        exact ⟨Q, Qb, 0, 0, 0, fun q => absurd q h1, fun _ => ⟨h'.star, h'.vacuum, h'.variation⟩⟩
      · exact ⟨0, 0, 0, 0, 0, fun q => absurd q h1, fun q => absurd q h2⟩
  choose Q Qb a r rb h1 h2 using key
  refine ⟨fun s => withBoth (P.limit s) (Q s) (Qb s) (a s) (r s) (rb s), fun s => ⟨_, _, _, _, _, rfl⟩, fun s _ => built_with (ch s (built s)) _ _ _ _ _,
    fun s => ?_, ⟨fun s ⟨a', r', rb', h⟩ => h1 s ⟨a', r', rb', { h with }⟩,
      fun s ⟨Q', Qb', h⟩ => h2 s ⟨Q', Qb', h.star, h.vacuum, h.variation⟩⟩⟩
  have := na s
  exact ⟨this.φ, this.φb, this.R, this.J, this.Jb, this.Θ, this.δ, this.δb⟩

/-! ## The leaves -/

variable {P : Programme} {E : Euclid P}

/-- Not a leaf: it follows from `NameList.TotalVariationHalf` (Halves.lean). With zero vacuum energy the sum over the fields of a word, with the variation of one field each, has the value zero.
Source: OA `overlap_schedule_symmetry_dec26.md` Theorem 2 (a), (3): "$\sum_i\pm\,\omega\big(\overline O(V_1;g_1)\cdots\overline O(\mathsf Q_\alpha V_i;g_i)
\cdots\overline O(V_n;g_n)\big)=0$". -/
def TotalVariation (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∀ α, (∀ w, SepA (tests w) → varied ((P.limit s).T.δ α) ω [] w = 0) ∧
      ∀ w, SepA (tests w) → varied ((P.limit s).T.δb α) ω [] w = 0

/-- Not a leaf: `currentStar_of_mirror` (Half.lean) proves it. The reflection takes the time component of `J` to that of `J̄`.
Source: OA `overlap_schedule_symmetry_dec26.md` §8: "$\bar J$ is the reflection of $J$". The sign is that of `Q̄ = -Q^*`. -/
def CurrentStar (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∀ α, (P.limit s).T.star ((P.limit s).T.J 0 α) = -(P.limit s).T.Jb 0 α

/-- **Leaf, routine.** Variations of the labels that obey the algebra, respect the adjoint, and have total variation zero in the vacuum
come from operators. Proof: on local vectors put `Q φ₁⋯φₙ Ω = Σ ± φ₁⋯φ_{δVᵢ}⋯φₙ Ω`. The total variation and `star` give
`⟨w, Q̄ v⟩ = -⟨Q w, v⟩` there, so `Q` is well defined, since local vectors are dense. By `mixed` the sum `‖Q_α v‖² + ‖Q̄_α v‖²` is
`a ⟨v, (combination of H and P) v⟩`, and `Q` commutes with `H`, which acts on the tests. So `Q` is bounded between energy norms, and `cyclic` extends
it to all smooth vectors; `field_bound` keeps the variation. -/
def ChargesFromLabels : Prop := ∀ T : Theory, Fields T → Relativity T → FieldInjective T →
  (∀ α V, T.par (T.δ α V) = -T.δ α (T.par V) ∧ T.par (T.δb α V) = -T.δb α (T.par V)) →
  (∀ α α' V, T.δ α (T.δb α' V) + T.δb α' (T.δ α V) = (T.a : ℂ) • T.dd α α' V) →
  (∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V))) →
  (∀ α (l : Word T.L), (∀ p ∈ l, HasCompactSupport p.2) → varied (T.δ α) (vev T) [] l = 0 ∧ varied (T.δb α) (vev T) [] l = 0) →
  ∃ Q Qb, Charges.ChargeActionT (withQ T Q Qb)

/-- **Leaf, routine.** The vacuum energy is zero, and the localized charge of the odd current `J_α` varies each field by `δ_α`.
Then the total variation of each product of fields has vacuum value zero. A statement about one theory; no lattice and no limit occurs.
Proof on paper: let `B` be the product and `Q` the charge with a profile of radius `n` that contains all supports. If `B` has an even number of fermions, the variation is odd and has
vacuum value zero. If the number is odd, the total variation is the vacuum value of `QB + BQ`. It is the same for every such profile, and for every translate of `B` inside the profile.
With zero vacuum energy the vectors `QΩ`, `Q*Ω` have norm `O(n)`: only the edge of the profile counts. The mean of `~ n³` translates of `B` at spacelike distance from each other gives
vectors of norm `O(n^(-3/2))`, since the translates anticommute. The product goes to 0.
Source of the claim: OA `overlap_schedule_symmetry_dec26.md` Theorem 2 (a), (3), where it is a statement on limit functionals (`NameList.TotalVariationHalf`). -/
def TotalFromCharge : Prop := ∀ T : Theory, Fields T → Locality T → Relativity T → EnergyZero T → (∀ V, T.par (T.star V) = T.star (T.par V)) → ∀ α : Fin 2,
  T.par (T.J 0 α) = -T.J 0 α → T.par (T.Jb 0 α) = -T.Jb 0 α → T.star (T.J 0 α) = -T.Jb 0 α →
  (∀ (V : T.L) (g f : Test) (ρ τ r : ℝ), InDiamond ρ g → 2 * ρ + τ < r → ChargeProfile τ r f →
    T.field (T.J 0 α) f * T.field V g - T.field (T.par V) g * T.field (T.J 0 α) f = T.field (T.δ α V) g) →
  ∀ l : Word T.L, (∀ p ∈ l, HasCompactSupport p.2) → varied (T.δ α) (vev T) [] l = 0

/-! ## The adjoint of a variation -/

/-- The adjoint of the commutator with a real charge density. -/
theorem star_variation {T : Theory} (hf : Fields T) (inj : FieldInjective T) (starJ : ∀ α, T.star (T.J 0 α) = -T.Jb 0 α)
    (star_par : ∀ V, T.par (T.star (T.par V)) = T.star V)
    (com : ∀ (h : Test), HasCompactSupport h → ∃ f : Test, (∀ x, conj (f x) = f x) ∧ ∀ V α,
      (∀ k : Test, (k = h ∨ k = Deriv.cj h) → T.field (T.J 0 α) f * T.field V k - T.field (T.par V) k * T.field (T.J 0 α) f = T.field (T.δ α V) k ∧
      T.field (T.Jb 0 α) f * T.field V k - T.field (T.par V) k * T.field (T.Jb 0 α) f = T.field (T.δb α V) k))
    (α : Fin 2) (V : T.L) : T.star (T.δ α V) = T.δb α (T.star (T.par V)) := by
  refine sub_eq_zero.1 (inj _ fun h hh => ?_)
  obtain ⟨f, fr, c⟩ := com h hh
  have c1 := (c V α (Deriv.cj h) (Or.inr rfl)).1
  have c2 := (c (T.star (T.par V)) α h (Or.inl rfl)).2
  rw [star_par] at c2
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← c2]
  refine LinearMap.ext fun w => Subtype.ext ?_
  have cc : ∀ x, h x = conj (Deriv.cj h x) := fun x => by rw [Deriv.cj_apply, Complex.conj_conj]
  have key : ∀ v : T.U.smooth, ⟪(T.field (T.star (T.δ α V)) h w : T.H), (v : T.H)⟫_ℂ =
      ⟪((T.field (T.Jb 0 α) f * T.field (T.star (T.par V)) h - T.field (T.star V) h * T.field (T.Jb 0 α) f) w : T.H), (v : T.H)⟫_ℂ := by
    intro v
    rw [← hf.field_star (T.δ α V) (Deriv.cj h) h cc v w, ← c1]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, inner_sub_left, inner_sub_right]
    rw [hf.field_star (T.J 0 α) f f (fun x => (fr x).symm), hf.field_star V (Deriv.cj h) h cc, hf.field_star (T.par V) (Deriv.cj h) h cc,
      hf.field_star (T.J 0 α) f f (fun x => (fr x).symm), starJ]
    simp only [map_neg, LinearMap.neg_apply, Submodule.coe_neg, inner_neg_left]
    ring
  have k := key (T.field (T.star (T.δ α V)) h w -
    (T.field (T.Jb 0 α) f * T.field (T.star (T.par V)) h - T.field (T.star V) h * T.field (T.Jb 0 α) f) w)
  rw [← sub_eq_zero, ← inner_sub_left, ← Submodule.coe_sub] at k
  exact sub_eq_zero.1 (by simpa using inner_self_eq_zero.1 k)

theorem star_par_of_built {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (r : RotationClauses G o) (B : Built S G o M) (V : M.T.L) :
    M.T.par (M.T.star (M.T.par V)) = M.T.star V := by
  obtain ⟨V, rfl⟩ := B.onto V
  have h := r.star_rot (-1) (-1) (-1) (-1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by ext i j; fin_cases i <;> fin_cases j <;> simp) V
  have h1 : M.T.star (M.T.par (M.read V)) = M.T.par (M.T.star (M.read V)) := by
    rw [par_read B, B.star, B.star, par_read B]
    exact (null_iff B _ _).1 h
  rw [h1, Xi.par_par]

/-! ## The theorem -/

/-- The adjoint of a variation is the mirror variation of the adjoint: from the fluxes of `J`, `J̄` and `CurrentStar`. -/
theorem starVariation (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E)
    (odd : Energy.OddCurrents P) (cons : Charges.CurrentConserved P) (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (cs : CurrentStar P)
    (s : Selection P.R) (e0 : EnergyZero (P.limit s).T) (α : Fin 2) (V : (P.limit s).T.L) :
    (P.limit s).T.star ((P.limit s).T.δ α V) = (P.limit s).T.δb α ((P.limit s).T.star ((P.limit s).T.par V)) := by
  have B := built l c chosen s
  have ax : Axioms s.S (E.G s) (E.o s) := ⟨l.points s, l.trans s, l.rot s, l.der s, l.refl s, l.bound s⟩
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  have w := ward s B.onto e0 id e _ strictMono_id he hω
  refine star_variation B.fields (mixtureInjective_of_leaves l c chosen s) (cs s e0) (star_par_of_built (l.rot s) B) (fun h hh => ?_) α V
  obtain ⟨ρ, hρ⟩ := WardProof.inDiamond_of_compact h hh
  obtain ⟨f, hf⟩ := exists_profile (max 1 (2 * ρ + 2)) (by positivity)
  refine ⟨f, fun x => ?_, fun V α k hk => ?_⟩
  · obtain ⟨-, η, χ, e, -⟩ := hf
    rw [e, Complex.conj_ofReal]
  have hk' : InDiamond ρ k := by
    rcases hk with rfl | rfl
    · exact hρ
    · intro x hx
      refine hρ x (closure_mono (fun y hy => ?_) hx)
      intro z; exact hy (by rw [Deriv.cj_apply, z, map_zero])
  have m : 2 * ρ + 1 < max 1 (2 * ρ + 2) := lt_max_of_lt_right (by linarith)
  exact ⟨ChargeWitness.commutator_of_vev B.fields _ _ _ _ _ _ fun a b ha hb =>
      real _ _ _ _ ax B _ _ (fun μ => ((odd s).1 μ α).1) ((cons s e0).1 α) _ r (w α).1 a b ha hb V f k ρ 1 _ hk' m hf,
    ChargeWitness.commutator_of_vev B.fields _ _ _ _ _ _ fun a b ha hb =>
      real _ _ _ _ ax B _ _ (fun μ => ((odd s).1 μ α).2) ((cons s e0).2.1 α) _ r (w α).2 a b ha hb V f k ρ 1 _ hk' m hf⟩

/-- **The leaf `ChargeAction`.** -/
theorem chargeAction_of_total (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E)
    (odd : Energy.OddCurrents P) (cons : Charges.CurrentConserved P) (spin : Charges.ChargeSpin P) (algebra : Charges.LabelAlgebra P)
    (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (closed : ChargesFromLabels) (total : TotalVariation P) (cs : CurrentStar P)
    (supplied : Supplied P) : Charges.ChargeAction P := by
  intro s e0
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  have t := total s B.onto e0 id e _ strictMono_id he hω
  exact supplied.charges s (closed _ B.fields B.relativity (mixtureInjective_of_leaves l c chosen s)
    (fun α V => ⟨Charges.par_δ (spin s e0) α V, Charges.par_δb (spin s e0) α V⟩) (algebra s e0).mixed
    (starVariation l c chosen words odd cons ward real cs s e0)
    fun α l hl => ⟨vev_of_total B cl r (t α).1 l hl, vev_of_total B cl r (t α).2 l hl⟩)

end LatticeDag.Action
