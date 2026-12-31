import TargetReconstruction.Statements.TargetCutoffs
import TargetReconstruction.Statements.PointsFromWords

/-!
# One lattice for all correlations: statements (Steps 14 and 15)

`WordInputs` speaks about two things: the lattice correlations of `Paper.Target` (clause `limit`), and correlations `C m` at the periods, for all labels (clauses `periodic`, `words`). That both have the same limit is the clause
`LatticeLimit.converges`, and no note proves it. Here the correlations `C m` *are* the cutoff limits on the lattice of `Paper.Target`, for local fields `SiteFields` with labels in `V` that contain the fields of the target. Then:

* `ConvergesFromCutoffs`: `LatticeLimit.converges` follows. This is a closed statement on limits. **It is not proved here.**
* `OneLatticeInputs` is the list of inputs with this choice, and `OneLatticeInputs.toWords` gives `WordInputs`. Seven clauses of `PeriodicLaws` follow from `TargetCutoffs`.

**What is given and what is asked.** Given is the convergence for *products* of test functions: first the cutoff at each period, then the period. Asked is the convergence for each test function of all points together, with compact support at decreasing
times.

**The argument, on paper.** Let `K` be the support of the test function, a compact set of decreasing times.
1. A partition of one on `K` reduces to the case that `K` is in a product of boxes `B i`, and that the times in `B i` are later than those in `B j` for `i < j`. For all long periods these boxes are inside the torus, and words with such supports are `Separate`. The
   threshold for the period depends on the boxes only, so it is the same for all products. By `BoxWords` the values are then `latticeCorrelation`.
2. At a fixed period and cutoff, `latticeCorrelation` is a finite sum over values of the test function at points. So it is a continuous multilinear form on products, and a continuous linear form on all test functions.
3. At a fixed long period these forms converge for each product, so they are bounded for each product. The functions with support in a box form a complete metric space. By Baire's theorem one bound with a finite order holds for all cutoffs. The order may
   depend on the period.
4. A test function with support in the product of the boxes is a sum of products (Fourier series in a larger box, times fixed cutoff functions) with coefficients that decrease faster than each power of the frequency. With 3. the sum and the limit of the cutoff
   can be exchanged. So the limit `S m` exists for all such test functions, and it is the sum of the limits of the products.
5. The limits at the periods are again continuous multilinear forms, and they converge for each product. Baire's theorem gives one bound for all long periods. The second limit follows as in 4., and it is the integral against the function `G`, since this is true for products and
   `G` is continuous on the compact set.

**The bound `LatticeLimit.bounded` is not used.** It does not follow either: in 3. the order may grow with the period, and then no single order serves a whole tail of periods. It stays an input. Guo's `lattice_iff` (#2321) says that, given `converges`, one common order with
constants that depend on the period is enough.

**The time factors.** In `LatticeLimit.converges` the function `G` for labels `j (unit l)` is multiplied by `timeFactor l`, a power of `-i`. So the lattice fields of the target belong to the labels `timeFactor l • j (unit l)`. This is the map `timed j`. The only linear relation that `TargetLabels` asks between the labels of the target is the antisymmetry of the field
strength, and `Paper.fieldStrength` has it exactly; so `target` asks only that `Z` respects it.

**What the list asks.** The correlations of *all* labels on the lattice of the target converge at each period (`cutoffs`). `WordInputs` did not name the lattice on which the correlations at the periods are constructed. The notes have the estimates (`many`, `words`, `cutoffs`), the positivity and the
Ward laws for their own lattice; here they are asked for this one. The right angles, `star_star` and `star_rot` are asked for the limit (`turns`): with one forward plaquette the right angles are not exact at a cutoff.

**No circle.** `smooth` and `integral` in `ConvergesFromCutoffs` come from `PointsFromWords`, which uses `PeriodicLaws` and `WordLaws` only. No step uses the cone, all rotations or a Hilbert space.

This file has definitions only, except for the composition.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The labels of the target with their time factors: `unit l` goes to `timeFactor l • j (unit l)`. -/
def timed (j : (Field → ℂ) →ₗ[ℂ] V) : (Field → ℂ) →ₗ[ℂ] V := j ∘ₗ LinearMap.pi fun l => timeFactor l • LinearMap.proj l

/-- **From products to all test functions.** The conclusion is the clause `converges` of `LatticeLimit`, for the spacings `p m / N m n`. No uniform bound is assumed. -/
def ConvergesFromCutoffs : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (F : ∀ m n, SiteFields o (N m n)) (C : ℕ → Word V → ℂ) (G : Points V),
    IsCutoff c → Tendsto p atTop atTop → (∀ m n, (F m n).IsTarget (timed j) (Z m n)) →
    -- first the cutoff, at each period
    (∀ m w, Separate (p m) w → Tendsto (fun n => (F m n).value (p m) (β m n) c w) atTop (𝓝 (C m w))) →
    -- then the period
    (∀ w, Decreasing w → Tendsto (fun m => C m w) atTop (𝓝 (value G w))) →
    (∀ k v, ContinuousOn (fun y => G k y v) {y | Function.Injective y}) →
    ∃ S : ℕ → ∀ k, (Fin k → Field) → 𝓢(Fin k → Space, ℂ) → ℂ,
      (∀ k l f, TimeOrdered f → ∀ᶠ m in atTop,
        Tendsto (fun n => latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f) atTop (𝓝 (S m k l f))) ∧
      ∀ k l f, TimeOrdered f → Tendsto (fun m => S m k l f) atTop
        (𝓝 (∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) * G k y fun i => j (unit (l i))))

/-- **Inputs on one lattice.** The fields are those of `WordInputs`, with these changes. New data are the local fields `F`. The spacings are `p m / N m n`. In place of `limit` there are its choices and its bound, without `converges`. In place of `periodic` there are
`turns` and `remaining`; the other seven clauses of `PeriodicLaws` follow. The correlations `C` are the limits of the cutoff, by `cutoffs`. -/
structure OneLatticeInputs where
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
  W : Word V → ℂ
  c : SU2 → ℝ
  /-- The periods. -/
  p : ℕ → ℝ
  /-- The number of sites in one direction, at the period `p m` and the cutoff `n`. -/
  N : ℕ → ℕ → ℕ+
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  /-- The local fields on the lattice of the target, for all labels. -/
  F : ∀ m n, SiteFields o (N m n)
  /-- Their correlations at the periods, after the cutoff limit. -/
  C : ℕ → Word V → ℂ
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  /-- Choices (Steps 13 to 15, *paper*). -/
  cutoff : IsCutoff c
  period : ∀ m, 0 < p m
  sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop
  coupling : ∀ m, Tendsto (β m) atTop atTop
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  /-- The fields of the target are the lattice fields of `Paper.Target`, exactly at each cutoff. -/
  target : ∀ m n, (F m n).IsTarget (timed j) (Z m n)
  /-- Step 14 (*paper*, for the lattice of the notes): at each period the correlations of all labels converge, for words with separate supports.
  One satisfies it with cut data, as at `CutoffLaws.limit`: at the period `p m`, `F m n` is the field of the part of the label of dimension at most `D m`, and `D m → ∞` slowly. Since `target` is exact at every `m`, the cut `D m` has to
  contain the labels of the target from the first `m` on. -/
  cutoffs : ∀ m w, Separate (p m) w → Tendsto (fun n => (F m n).value (p m) (β m n) c w) atTop (𝓝 (C m w))
  /-- The clause `bounded` of `LatticeLimit`. -/
  bounded : ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
      ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f‖ ≤ B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f
  /-- The right angles and the adjoint labels, for the limits (Steps 17 and 18, *paper*). -/
  turns : ∀ m, TurnLaws o (p m) (C m)
  remaining : Remaining o p C
  words : WordLaws W C
  variation : VariationLaws o (pointsOf W) j d δ z y R n
  labels : TargetLabels o o' j
  laws : LabelLaws (pointsOf W) j d δ (fun α => o.adjointVariation (δ α)) z y w
  flux : UpperFluxLaws o (pointsOf W) j δ z y
  interaction : ShortDistance o (pointsOf W) j
attribute [instance] OneLatticeInputs.group OneLatticeInputs.module

/-- **The root on one lattice.** -/
def RootFromOneLattice : Prop := Nonempty OneLatticeInputs → Paper.SuperYangMills

/-! ## The composition -/

omit [AddCommGroup V] [Module ℂ V] in
/-- Decreasing times are different times. -/
theorem Decreasing.disjoined {w : Word V} (h : Decreasing w) : Disjoined w :=
  Timed.disjoined ⟨h.1, h.2.imp fun {_ _} h => Or.inl h⟩

theorem OneLatticeInputs.periodic (X : OneLatticeInputs) (h : TargetCutoffs) (g : FirstFromCutoff) : PeriodicLaws X.o X.p X.C :=
  periodicLaws_of_parts (fun m => firstLaws_of_target h g X.o (X.F m) (X.period m) X.cutoff (X.sites m) (X.cutoffs m)) X.turns X.remaining

theorem OneLatticeInputs.limit (X : OneLatticeInputs) (h : TargetCutoffs) (g : FirstFromCutoff) (q : PointsFromWords) (a : ConvergesFromCutoffs) :
    LatticeLimit (pointsOf X.W) X.j X.c X.N (fun m n => X.p m / X.N m n) X.β X.Z where
  cutoff := X.cutoff
  positive m n := div_pos (X.period m) (by exact_mod_cast (X.N m n).pos)
  spacing m := (X.sites m).const_div_atTop (X.p m)
  coupling := X.coupling
  period r := (X.remaining.periods.eventually_ge_atTop r).mono fun m hm => Eventually.of_forall fun n => by
    have hN : (X.N m n : ℝ) ≠ 0 := by exact_mod_cast (X.N m n).ne_zero
    rwa [mul_div_cancel₀ _ hN]
  blocks := X.blocks
  converges := by
    obtain ⟨hs, hv⟩ := q X.V X.o X.W X.p X.C (X.periodic h g) X.words
    exact a X.V X.o X.j X.c X.p X.N X.β X.Z X.F X.C (pointsOf X.W) X.cutoff X.remaining.periods X.target X.cutoffs
      (fun w hw => hv w hw.disjoined ▸ X.words.limit w hw.disjoined) fun k v => (hs k v).continuousOn
  bounded := X.bounded

/-- `WordInputs` with the correlations on the lattice of the target. -/
def OneLatticeInputs.toWords (X : OneLatticeInputs) (h : TargetCutoffs) (g : FirstFromCutoff) (q : PointsFromWords) (a : ConvergesFromCutoffs) : WordInputs where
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
  a := fun m n => X.p m / X.N m n
  β := X.β
  Z := X.Z
  p := X.p
  C := X.C
  R := X.R
  n := X.n
  countable := X.countable
  limit := X.limit h g q a
  periodic := X.periodic h g
  words := X.words
  variation := X.variation
  labels := X.labels
  laws := X.laws
  flux := X.flux
  interaction := X.interaction

theorem rootFromOneLattice_of (h : TargetCutoffs) (g : FirstFromCutoff) (q : PointsFromWords) (a : ConvergesFromCutoffs) (r : RootFromWords) : RootFromOneLattice :=
  fun ⟨X⟩ => r ⟨X.toWords h g q a⟩

end
end TargetReconstruction
