import Paper.Step03
import TargetReconstruction.Statements.OpenInputs
import TargetReconstruction.Statements.EnergySlope

/-!
# The vacuum energy on the lattice of the target: statement (Steps 14, 15, 30 (a))

`EnergyInputs` does not say that the functions of its `Energy.Model` are partition functions, so as a statement of existence it asks for no more than `WordInputs` (take a constant model). `OpenInputs` has the vacuum energy as the bare clause `flux.vacuum` of every limit.
This file ties the two together.

* `twistedIntegral`: the partition function `Z_P` on the lattice of `Paper.Target`, with one unit of 't Hooft flux and a periodic gluino. `Paper` has only `Z_A = latticeIntegral .. 1`.
* `Energy.Partitions`: the family of lattices, bare couplings and scalar factors, and `Partitions.model`, the `Energy.Model` made of its partition functions.
* `Partitions.Estimates`: the estimates that remain; `Estimates.good` derives `GoodNoGrowth` from them.
* `BoundArray`, `EnergyBoundInputs`, `RootFromEnergyBounds`: the clauses of `OpenInputs`, with the vacuum energy taken from the partition functions and only for periods with bounded deficits.
* `rootFromEnergyBounds_of`: the root from `SelectionNoGrowth` and `RootFromOpen`. The second follows from closed theorems that are proved (`rootFromOpen_of`). The first is not proved in Lean 4.32.

**`Z_P` as it is written here.** In the vacuum energy note (§1) the links of P obey `U(b + n e_μ) = Ω_μ U(b) Ω_μ⁻¹` for the first two axes, with `Ω₁Ω₂ = -Ω₂Ω₁`, and the gluino obeys `X(o + n e_μ) = Ad(Ω_μ) X(o)`. All other conditions are periodic, those of the spin too. Put `Ω_μ` into the links
that cross the seam `μ` ("Charge", same section): `Ũ(b) = U(b) Ω_μ` there, `Ũ = U` elsewhere. Haar measure does not change. The hops of the gluino become those of a periodic field in the links `Ũ`. A plaquette of `U` becomes the plaquette of `Ũ`, conjugated, and times `-1` where both seams meet, because there
`Ω₁Ω₂` stands in place of `Ω₂Ω₁`. So P is the periodic lattice with one central sign `-1` at one plaquette of each plane parallel to the axes 1, 2 (`fluxSign`). Its place in the plane is arbitrary: `U ↦ -U` for the links of axis 1 at one value of `(x₁, x₂)` and all `x₃, x₄` moves it by one step, and the gluino, which is in the adjoint representation, does not see such signs. This derivation is on paper; in Lean `twistedIntegral` is a definition.

**Two lattices.** As in `latticeIntegral`, the gauge field lives on the lattice with `2N` points in each direction, and the gluino on the one with `N` points; its link is the product of two links of the gauge field (`fermionLinks`). `fluxSign` belongs to a plaquette of the fine lattice. The gluino does not see it: `periodicHopping` contains
the links in the adjoint representation only. The note has one lattice for both fields. So the estimates below are asked for this lattice, not for that of the note, as at `OneLatticeInputs`.

**What is a theorem now, and what is not.** Against `EnergyInputsNoGrowth`:

| clause | here |
|---|---|
| `ratio`, `same` | theorems: both sides are ratios of partition functions of one lattice at one bare coupling |
| `real` | follows from `0 < Z_A` (upstream's Step 3, `Paper.step03`), `0 ≤ Z_P` (`nonneg`, see below) and the choice of real numbers |
| `scalar` | only the scalar factors `u` are compared, `Z_A` drops out (Division periods (2)) |
| `one`, `volume` | the volume is `(p i / p 0)^4`; elementary conditions on the periods |
| `size`, `twist`, `small`, `coupling`, `rate`, `shift`, `sign` | **estimates**, the same propositions as before, now about these partition functions. None is proved in Lean for this lattice |

Against `OpenInputs`: the coupling and the periods are not given in advance any more, they are selected. `bounded`, `words`, `laws` are asked for periods with bounded deficits only, as in Schedule symmetry, Proposition 1; for other periods the notes do not prove them. The clause `rest` is replaced by `energy`: in each limit the energies
of the model converge along a subsequence of the periods, and if their limit is not positive, the data exist. On paper the limit is a positive multiple of the energy density of the limit theory (Vacuum energy (13)), so its sign is that of `flux.vacuum`.
A proof of `energy` may use `ℓ ≤ 0`, also together with positivity, which then gives that the energy density is zero. It must not use the selection, nor that the energy density is zero for all couplings: the premise `ℓ ≤ 0` comes from the selection, and a proof through either of them would go in a circle.

**`nonneg` is finite and closed.** It is asked here as a clause, but it is no estimate. On paper it holds for all `N`, `β` and every cutoff `c`, by the argument of Step 3: where the weight is not zero, the massive operator is invertible for `0 < m ≤ 1`, its Pfaffian divided by that of `C` is real and continuous in `m`, and it is one at `m = 1`.
The argument needs the bound `Regular` for the links of the gluino. That bound is about the plaquettes in the adjoint representation. The cutoff puts `fluxSign * plaquette` near one, so at the corner the plaquette itself is near `-1`, and its adjoint matrix is near one like all others. The other difference to Step 3 is the periodic
condition in place of the antiperiodic one; the massless operator may then have zero modes, so the statement is `0 ≤ Z_P` and not `0 < Z_P`.

**Not less physics.** It removes no estimate of the notes. It says which numbers have to be estimated, and excludes the constant model.
As at `OneLatticeInputs`, the price is that the estimates are asked for the lattice of the target.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology SchwartzMap ComplexOrder
noncomputable section

/-! ## The ensemble P -/

section Twisted
variable {N : ℕ+}

/-- The element `-1` of the center. -/
def minusOne : SU2 := ⟨-1, by simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, Matrix.det_neg]⟩

/-- One unit of flux in the plane of the first two axes: the sign `-1` at one corner of each such plane. -/
def fluxSign (x : Lattice N) (i j : Fin 4) : SU2 := if i = 0 ∧ j = 1 ∧ x 0 = 0 ∧ x 1 = 0 then minusOne else 1

/-- As `wilsonWeight`, with the flux. -/
def twistedWeight (β : ℝ) (c : SU2 → ℝ) (U : GaugeField N) : ℝ :=
  ∏ p : Lattice N × Fin 4 × Fin 4, if p.2.1 < p.2.2 then
    Real.exp (β/2 * (trace (fluxSign p.1 p.2.1 p.2.2 * plaquette U p.1 p.2.1 p.2.2).val).re) * c (fluxSign p.1 p.2.1 p.2.2 * plaquette U p.1 p.2.1 p.2.2) else 1

/-- As `hopping`, without the sign at the seam: the gluino is periodic on all axes. -/
def periodicHopping (U : GaugeField N) (i : Fin 4) : FieldOp N :=
  of fun p q => if p.1 + unitStep i = q.1 then (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * adjoint (U (p.1,i)) p.2.2 q.2.2 else 0

/-- As `wilson`. -/
def periodicWilson (U : GaugeField N) : FieldOp N :=
  -1 + ∑ i, ((1 - (1/2:ℝ) • (periodicHopping U i + star (periodicHopping U i))) + onSpin (gamma i) * ((1/2:ℝ) • (periodicHopping U i - star (periodicHopping U i))))

open scoped Matrix.Norms.L2Operator in
/-- As `overlap`. -/
def periodicOverlap (U : GaugeField N) : FieldOp N :=
  (1/2:ℝ) • (1 + onSpin gammaFive * cfc Real.sign (onSpin gammaFive * periodicWilson U))

/-- `Z_P`, not normalized. The formula is that of `latticeIntegral` for the observable `1`. -/
def twistedIntegral (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  ∫ U : GaugeField (N*2), twistedWeight β c U * berezin (gaussian (onSpin chargeConj * periodicOverlap (fermionLinks U))) ∂gaugeMeasure (N*2)

end Twisted

/-- `Z_A`. The constant `massIntegral N` fixes the orientation of the gluino variables; it depends on the number of sites only. -/
def partitionA (N : ℕ+) (c : SU2 → ℝ) (β : ℝ) : ℝ := (latticeIntegral (N := N) β c (fun _ => 1) / massIntegral N).re

/-- `Z_P`, with the same constant. -/
def partitionP (N : ℕ+) (c : SU2 → ℝ) (β : ℝ) : ℝ := (twistedIntegral N β c / massIntegral N).re

theorem partitionA_pos (N : ℕ+) {c : SU2 → ℝ} (h : IsCutoff c) (β : ℝ) : 0 < partitionA N c β :=
  (Complex.lt_def.1 ((step03 (N := N)).2.2.1 β c h).2.1).1

/-! ## The family of lattices -/

namespace Energy

/-- **The partition functions on the lattices of the target.** Choices only (Step 13, *paper*): periods `p i` (in the notes `3^i` times the first one), numbers of sites `n i N` at the depth `N`, bare couplings `b i N δ` and scalar factors `u i N δ`, for a real parameter `δ` in `[lo, hi]` that is continued to complex values. -/
structure Partitions where
  c : SU2 → ℝ
  p : ℕ → ℝ
  n : ℕ → ℕ → ℕ+
  (R lo hi C₁ : ℝ)
  (k K : ℕ)
  /-- The bare coupling. -/
  b : ℕ → ℕ → ℂ → ℂ
  /-- The scalar that is taken out, `u₀` of the notes. -/
  u : ℕ → ℕ → ℝ → ℝ
  /-- The continuations of `e^{-u} Z_A` and `e^{-u} Z_P` in `δ`. -/
  F : ℕ → ℕ → ℂ → ℂ
  FP : ℕ → ℕ → ℂ → ℂ
  cutoff : IsCutoff c
  period : ∀ i, 0 < p i
  periods : Tendsto p atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ i in atTop, ∃ H : ℕ, p i = 2 * H * ℓ
  first : ∀ i, p 0 ≤ p i
  third : ∀ i, 3 * p i ≤ p (i + k)
  sites : ∀ i, Tendsto (fun N => (n i N : ℝ)) atTop atTop
  /-- The box `i + k` at the depth `N` and the box `i` at the depth `N + K` are the same lattice. -/
  same : ∀ i N, n (i + k) N = n i (N + K)
  bare : ∀ i N, ∀ δ ∈ Icc lo hi, (b i N δ).im = 0
  F_eq : ∀ i N, ∀ δ ∈ Icc lo hi, F i N δ = (Real.exp (-u i N δ) * partitionA (n i N) c (b i N δ).re : ℝ)
  FP_eq : ∀ i N, ∀ δ ∈ Icc lo hi, FP i N δ = (Real.exp (-u i N δ) * partitionP (n i N) c (b i N δ).re : ℝ)

/-- The model of `EnergyInputs` made of these partition functions. -/
def Partitions.model (P : Partitions) : Model where
  R := P.R
  lo := P.lo
  hi := P.hi
  C₁ := P.C₁
  k := P.k
  K := P.K
  V i := (P.p i / P.p 0)^4
  F := P.F
  FP := P.FP
  b := P.b
  q i N β := partitionP (P.n i N) P.c β / partitionA (P.n i N) P.c β

/-- **The estimates that remain.** `size` to `sign` are the clauses of `GoodNoGrowth` for the model of the partition functions, except `scalar`. -/
structure Partitions.Estimates (P : Partitions) : Prop where
  R : 0 < P.R
  lo : 0 ≤ P.lo
  hi : P.hi ≤ P.R / 8
  C₁ : 0 < P.C₁
  space : P.lo + 4 * P.C₁ ≤ P.hi
  /-- The Pfaffian of P has one sign (Vacuum energy §1). Finite; not proved here. -/
  nonneg : ∀ i N, ∀ δ ∈ Icc P.lo P.hi, 0 ≤ partitionP (P.n i N) P.c (P.b i N δ).re
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (P.F i N) (Metric.ball 0 P.R) ∧ DifferentiableOn ℂ (P.FP i N) (Metric.ball 0 P.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖P.F i N z‖ ≤ Real.exp (M * P.model.V i) ∧ ‖P.FP i N z‖ ≤ Real.exp (M * P.model.V i)
  twist : ∀ i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP i N δ).re ≤ (P.F i N δ).re + ε
  small : ∃ A : ℝ, ∀ i < P.k, ∀ N, ∀ δ ∈ Icc P.lo P.hi, Real.exp (-A) ≤ (P.FP i N δ).re
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (P.b i N) (Metric.ball 0 P.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖deriv (P.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∀ i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y → c * (y - x) ≤ (P.b i N y).re - (P.b i N x).re
  shift : ∀ i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∃ δ' ∈ Icc (δ - P.C₁) δ, (P.b (i + P.k) N δ).re = (P.b i (N + P.K) δ').re
  /-- One lattice as two boxes: only the scalar factors differ. -/
  scalar : ∃ η : ℝ, ∀ i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∀ δ' ∈ Icc (δ - P.C₁) δ, (P.b (i + P.k) N δ).re = (P.b i (N + P.K) δ').re →
    P.u (i + P.k) N δ - P.u i (N + P.K) δ' ≤ η * P.model.V (i + P.k)
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c → ∀ H r e, P.model.At δ i c H r e → H ≤ K → -e ≤ ε
  /-- The bare coupling is weak: `b` is `β`, and the lattice spacing tends to zero (Step 13). -/
  weak : ∀ i, ∀ δ ∈ Icc P.lo P.hi, Tendsto (fun N => (P.b i N δ).re) atTop atTop

/-- **The model of the partition functions has all clauses of `GoodNoGrowth`.** -/
theorem Partitions.Estimates.good {P : Partitions} (E : P.Estimates) : P.model.GoodNoGrowth where
  R := E.R
  lo := E.lo
  hi := E.hi
  C₁ := E.C₁
  space := E.space
  one i := one_le_pow₀ ((one_le_div (P.period 0)).2 (P.first i))
  volume i := by
    have h : 3 * (P.p i / P.p 0) ≤ P.p (i + P.k) / P.p 0 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (P.third i) (P.period 0).le
    have h0 : 0 ≤ P.p i / P.p 0 := (div_pos (P.period i) (P.period 0)).le
    calc 81 * (P.p i / P.p 0)^4 = (3 * (P.p i / P.p 0))^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 4
  size := E.size
  real i N δ h := by
    have hA := partitionA_pos (P.n i N) P.cutoff (P.b i N δ).re
    have hP := E.nonneg i N δ h
    refine ⟨?_, ?_, ?_, ?_, P.bare i N δ h⟩
    · change (P.F i N δ).im = 0
      rw [P.F_eq i N δ h, ofReal_im]
    · change 0 < (P.F i N δ).re
      rw [P.F_eq i N δ h, ofReal_re]
      positivity
    · change (P.FP i N δ).im = 0
      rw [P.FP_eq i N δ h, ofReal_im]
    · change 0 ≤ (P.FP i N δ).re
      rw [P.FP_eq i N δ h, ofReal_re]
      positivity
  ratio i N δ h := by
    change partitionP _ _ _ / partitionA _ _ _ = (P.FP i N δ).re / (P.F i N δ).re
    rw [P.F_eq i N δ h, P.FP_eq i N δ h, ofReal_re, ofReal_re, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rfl
  twist := E.twist
  small := E.small
  coupling := E.coupling
  rate := E.rate
  same i N := by
    change (fun β => partitionP (P.n (i + P.k) N) P.c β / partitionA (P.n (i + P.k) N) P.c β) = _
    rw [P.same]
    rfl
  shift := E.shift
  scalar := by
    obtain ⟨η, hη⟩ := E.scalar
    refine ⟨η, fun i N δ hδ δ' hδ' hb => ?_⟩
    have h1 : δ ∈ Icc P.lo P.hi := ⟨by linarith [hδ.1, E.C₁, show P.model.lo = P.lo from rfl, show P.model.C₁ = P.C₁ from rfl], hδ.2⟩
    have h2 : δ' ∈ Icc P.lo P.hi := ⟨by linarith [hδ.1, hδ'.1, show P.model.lo = P.lo from rfl, show P.model.C₁ = P.C₁ from rfl], hδ'.2.trans hδ.2⟩
    have k : P.u (i + P.k) N δ - P.u i (N + P.K) δ' ≤ η * P.model.V (i + P.k) := hη i N δ hδ δ' hδ' hb
    change (P.F i (N + P.K) δ').re ≤ Real.exp (η * P.model.V (i + P.k)) * (P.F (i + P.k) N δ).re
    have hb' : (P.b (i + P.k) N δ).re = (P.b i (N + P.K) δ').re := hb
    rw [P.F_eq _ _ _ h1, P.F_eq _ _ _ h2, ofReal_re, ofReal_re, hb', P.same, ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (partitionA_pos _ P.cutoff _).le
  sign := E.sign

end Energy

/-! ## The bounds for the selected periods -/

/-- **The clauses of `OpenInputs` that are no choices, for one array of lattices.** `e m` is the energy of the model at the period `p m`, in the limit of the cutoffs. The clause `energy` replaces `rest`. -/
structure BoundArray (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) where
  Z : ℕ → ℕ → Matrix Field Field ℂ
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  /-- The clause `bounded` of `LatticeLimit`. -/
  bounded : ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
      ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f‖ ≤ B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f
  X : RawArray p N Z
  /-- Step 14. -/
  words : X.Bounded c β
  /-- Steps 5, 14, 17. -/
  laws : ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S
  /-- Steps 17, 22, 26, 27 and 30 (a). `ℓ` is, on paper, a positive multiple of the energy density of the limit `W`. -/
  energy : ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ (ℓ ≤ 0 → Nonempty (LimitData X W))

/-- **Inputs with the partition functions of the target, without convergence.** The null set of the couplings may depend on the cutoffs `c` and on the periods `q`, not on `s`. The renormalization `Z` and the fields may depend on everything. -/
structure EnergyBoundInputs where
  P : Energy.Partitions
  estimates : P.Estimates
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∀ᵐ δ : ℝ ∂volume.restrict P.model.window, ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r e : ℕ → ℝ) (B : ℝ),
    (∀ m, P.model.At δ (q (s m)) c (H m) (r m) (e m)) → (∀ m, H m ≤ B) →
      Nonempty (BoundArray P.c (fun m => P.p (q (s m))) (fun m n => P.n (q (s m)) (c n)) (fun m n => (P.b (q (s m)) (c n) δ).re) e)

/-- **The root with the partition functions of the target.** -/
def RootFromEnergyBounds : Prop := Nonempty EnergyBoundInputs → Paper.SuperYangMills

/-! ## The composition -/

/-- If the energies tend to zero, an array gives the inputs. -/
theorem BoundArray.inputs {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (A : BoundArray c p N β e) (zero : Tendsto e atTop (𝓝 0)) (cutoff : IsCutoff c)
    (period : ∀ m, 0 < p m) (periods : Tendsto p atTop atTop) (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (coupling : ∀ m, Tendsto (β m) atTop atTop) : Nonempty OpenInputs :=
  ⟨{ c := c, p := p, N := N, β := β, Z := A.Z, cutoff := cutoff, period := period, periods := periods, cells := cells, sites := sites, coupling := coupling
     blocks := A.blocks, bounded := A.bounded, X := A.X, words := A.words, laws := A.laws
     rest := fun φ ψ S W hφ hψ hS hW => by
      obtain ⟨ℓ, t, ht, hℓ, h⟩ := A.energy φ ψ S W hφ hψ hS hW
      exact h (tendsto_nhds_unique hℓ (zero.comp (hψ.comp ht).tendsto_atTop)).le }⟩

theorem openInputs_of_energy (h : Energy.SelectionNoGrowth) (I : EnergyBoundInputs) : Nonempty OpenInputs := by
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := h I.P.model I.estimates.good
  have pos : volume I.P.model.window ≠ 0 := by
    have h0 := I.estimates.C₁
    have h1 := I.estimates.space
    change volume (Icc (I.P.lo + I.P.C₁) (I.P.hi - I.P.C₁)) ≠ 0
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict I.P.model.window)) := ae_neBot.2 fun h => pos (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hI, hA, he, s, hs, B, hB⟩, hT⟩ := (all.and (I.arrays c q hc hq)).exists
  obtain ⟨A⟩ := hT s hs (fun m => H (q (s m)) δ) (fun m => r (q (s m)) δ) (fun m => e (q (s m)) δ) B (fun m => (hA _).1) hB
  have hqs := (hq.comp hs).tendsto_atTop
  exact A.inputs (he.comp hs.tendsto_atTop) I.P.cutoff (fun m => I.P.period _) (I.P.periods.comp hqs)
    (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hc.tendsto_atTop)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hc.tendsto_atTop)

theorem rootFromEnergyBounds_of (h : Energy.SelectionNoGrowth) (r : RootFromOpen) : RootFromEnergyBounds := fun ⟨I⟩ => r (openInputs_of_energy h I)

end
end TargetReconstruction
