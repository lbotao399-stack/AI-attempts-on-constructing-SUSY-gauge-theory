import Paper.SmearedWard
import TargetReconstruction.Statements.OneLattice

/-!
# The conserved supercurrent from the lattice identity: statements (Steps 24, 25, 26 (a))

The clause `LabelLaws.conserved` says that the supercurrent of the limit has no divergence beside other fields. This file separates what is exact on the lattice of `Paper.Target` from what has to be estimated. **Nothing is proved here**, except for short consequences.

**The finite identity is not ours.** `Paper.step24` and `Paper.SmearedWard` (`paper/ward/SmearedWard.lean` on the branch of #1639) have the identity with two coefficients `a`, `b` for the variations of the links and of the gluino, and two coefficients `z`, `y` for the current.
`Paper.SmearedWard.remainder` is the breaking term for these coefficients: the response of the action, minus the divergence of the current on the lattice. `Paper.SmearedWard.tested` is the identity summed against a test function. Both are imported.

**What is asked** (three conditions, at one period `d`).
1. `SmoothFields`, `NearFields`: the lattice fields are differentiable in the links, and they depend only on links and gluinos near the site. These are conditions on the choice of the fields, not estimates. The fields of `Paper.Target` have them. If a field contains the overlap operator, it is not local in this sense.
2. `CurrentRead`: in the limit, the field with the label of the current agrees beside other fields with the current of `Paper.SmearedWard` for the coefficients `zz n`, `yy n`. Supersymmetry does not occur in it: it is a statement about the renormalization of `F λ`. It is exact if the matrix `Z` maps the two structures of the current
  to each other (`RowsRead`, `CurrentReadFromRows`). In general `Z` does not have this symmetry at a finite cutoff, and then `CurrentRead` is an **estimate**, like the comparison in packet 211.
3. `BreakingVanishes`: **the estimate of Step 25.** The breaking term with these coefficients, summed against a test function, tends to zero beside all other fields. The normalization `(d/N)³` is that of a divergence: `(d/N)⁴` for the sum over the sites, and one factor less because `remainder` is a difference and not a difference quotient.

**The third condition is not weaker than the conclusion.** On paper it is equivalent: given 1, 2 and the convergence of the correlations, the breaking term vanishes if and only if the current is conserved. Only the direction from the breaking to the current is stated in Lean (`ConservedFromBreaking`), since no later theorem needs the other one. So this file does not make Step 26 (a) easier. It says that Step 26 (a) is Step 25, for the lattice, the fields and the labels of this package.
The coefficients are free: with `a = b = zz = yy = 0` the third condition is empty, but then the second one says that the current itself is zero beside other fields. What the proof does is: the locality of the variation, its rule for products, the summation by parts, the passage from differences to derivatives in the limit, the factors `I` of the time components, and in `ConservedFromPeriods` the place of the odd current in the word and the passage from smeared fields to points.
If the conservation is proved in another way (packet 162 has a paper argument from the equations of motion), then `BreakingVanishes` follows from it and must not be used to prove it. Packet 110 has this converse too.

**No seam.** `remainder` has no sign for the antiperiodic gluino, so at the seam it is not small. All test functions of the current have their support inside the cell `|x_μ| < d/2`. This is enough, since the period grows.

**Fields at the same point.** Nothing is said here if the current meets another field. There the sum of the contact term and the breaking term is the flux exactly, by `tested`. A condition that this sum converges to the field with the label `δ α v` would be the clause `FluxLaws.flux` in other words. The paper gets Step 27 (a) from the expansion at short distance, not from Step 24.

**No circle.** `ConservedFromPeriods` uses `PeriodicLaws` and `WordLaws`, so the smooth functions of `PointsFromWords`. It uses no cone and no rotation by other angles. A proof of `WordLaws.momentum` must not use the conserved supercurrent from here.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The field `S_α` in the direction `μ`, with the factor of `LabelLaws.conserved`. -/
def flow (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (α μ : Fin 4) : V := (if μ = 3 then I else 1 : ℂ) • j (current z y μ α)

/-- The coefficients of the two structures of the current in `Paper.SmearedWard.mixed`, with the Euclidean matrices. -/
def structures (z y : ℂ) (μ ρ σ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := z • (gamma ρ * gamma σ * gamma μ) + y • (gamma μ * gamma ρ * gamma σ)

/-- The support is inside the cell `|x_μ| < d/2`. -/
def Central (d : ℝ) (f : Test) : Prop := ∀ x ∈ tsupport f, ∀ μ, |x μ| < d / 2

/-! ## Conditions on the lattice fields -/

/-- For each label the lattice fields are differentiable functions of the links, in the sense of `Paper.step24`. -/
def SmoothFields {o : Ops V} {N : ℕ → ℕ+} (F : ∀ n, SiteFields o (N n)) : Prop := ∀ v, ∀ᶠ n in atTop, ∀ x, Paper.Smooth ((F n).φ v x)

/-- **Locality.** The variation at the site `x` does not change the field at the site `y`, if the distance on the torus is at least `ε` and the cutoff is large. So the range of a field in units of length tends to zero. -/
def NearFields {o : Ops V} {N : ℕ → ℕ+} (F : ∀ n, SiteFields o (N n)) (d : ℝ) : Prop :=
  ∀ v, ∀ ε > 0, ∀ᶠ n in atTop, ∀ (x y : Lattice (N n)),
    (∀ m : Fin 4 → ℤ, ε ≤ ‖position (d / N n) x - position (d / N n) y - d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)‖) →
    ∀ (b : ℝ) α U, variation b x α ((F n).φ v y) U = 0

/-- The fields `w`, and to the right of them the lattice field `X`, summed over the sites against `f` with the weight `a ^ k`, where `a = d / N` is the spacing. -/
def SiteFields.beside {o : Ops V} {N : ℕ+} (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ) (k : ℕ) (w : Word V) (f : Test) (X : Lattice N → GaugeField (N*2) → Grassmann N) : ℂ :=
  ∑ x, ((d / N : ℝ) : ℂ)^k * f (position (d / N) x) * expectation β c fun U => (w.map fun e => F.smeared d e.1 e.2 U).prod * X x U

/-- **The field of the current is the current of the lattice identity**, with the coefficients `zz n α` and `yy n α`, beside other fields and in the limit. The coefficients may be different for the two chiralities. -/
def CurrentRead (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (zz yy : ℕ → Fin 4 → ℂ) : Prop :=
  ∀ α μ (w : Word V) (f : Test), Separate d (w ++ [(0,f)]) → Central d f →
    Tendsto (fun n => (F n).value d (β n) c (w ++ [(flow j z y α μ, f)]) - (F n).beside d (β n) c 4 w f fun x => SmearedWard.mixed (zz n α) (yy n α) x μ α) atTop (𝓝 0)

/-- **The breaking vanishes** (Step 25, open): the breaking term with the coefficients `a`, `b`, `zz`, `yy` tends to zero beside other fields. The four coefficients are linear in `remainder`, so the renormalization of the current is contained in them. -/
def BreakingVanishes (o : Ops V) (d : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (a b zz yy : ℕ → Fin 4 → ℂ) : Prop :=
  ∀ α (w : Word V) (f : Test), Separate d (w ++ [(0,f)]) → Central d f →
    Tendsto (fun n => (F n).beside d (β n) c 3 w f fun x => SmearedWard.remainder (β n) (wilsonFamily (N n) (β n) hc) (a n α) (b n α) (zz n α) (yy n α) x α) atTop (𝓝 0)

/-- The smeared current `J` is conserved beside other fields, at the period `d`. -/
def ConservedAt (d : ℝ) (S : Word V → ℂ) (J : Fin 4 → V) : Prop :=
  ∀ (w : Word V) (f : Test), Separate d (w ++ [(0,f)]) → Central d f → ∑ μ, S (w ++ [(J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f)]) = 0

/-! ## The statements -/

/-- **At one period: if the breaking vanishes, the current is conserved.** -/
def ConservedFromBreaking : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ) (z y : ℂ) (a b zz yy : ℕ → Fin 4 → ℂ),
    0 < d → Tendsto (fun n => (N n : ℝ)) atTop atTop → (∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) →
    SmoothFields F → NearFields F d → CurrentRead o d c β N F j z y zz yy →
    BreakingVanishes o d hc β N F a b zz yy → ∀ α, ConservedAt d S (flow j z y α)

/-- **From the periods to the points.** The conclusion is the clause `LabelLaws.conserved`; the hypothesis on `D` is the clause `LabelLaws.derivative`. -/
def ConservedFromPeriods : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (p : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ) (D : Fin 4 → V →ₗ[ℂ] V) (z y : ℂ),
    PeriodicLaws o p S → WordLaws W S → TargetLabels o o' j →
    (∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v)) (pointsOf W k x (Function.update u i (D μ v))) 0) →
    (∀ᶠ m in atTop, ∀ α, ConservedAt (p m) (S m) (flow j z y α)) → ∀ α, IsNull (pointsOf W) (∑ μ, (if μ = 3 then I else 1 : ℂ) • D μ (j (current z y μ α)))

/-! ## When the current is read exactly -/

/-- The matrix `Z` maps the current with the coefficients `z`, `y` to the current with the coefficients `z'`, `y'`. The factor `-I` belongs to the labels with their time factors. The field strength is antisymmetric. -/
def RowsRead (Z : Matrix Field Field ℂ) (z y z' y' : ℂ) (α : Fin 4) : Prop :=
  ∀ μ (X : Field → ℂ), (∀ ρ σ s, X (.strength ρ σ s) = -X (.strength σ ρ s)) → -I * ∑ ρ, ∑ σ, ∑ s, structures z y μ ρ σ α s * ∑ m, Z (.strength ρ σ s) m * X m = ∑ ρ, ∑ σ, ∑ s, structures z' y' μ ρ σ α s * X (.strength ρ σ s)

/-- Then `CurrentRead` holds, and the difference is zero at each cutoff. -/
def CurrentReadFromRows : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (Z : ℕ → Matrix Field Field ℂ) (z y : ℂ) (zz yy : ℕ → Fin 4 → ℂ),
    0 < d → IsCutoff c → (∀ n, (F n).IsTarget (timed j) (Z n)) → (∀ n α, RowsRead (Z n) z y (zz n α) (yy n α) α) → CurrentRead o d c β N F j z y zz yy

/-! ## Two short consequences -/

/-- The factors `I` agree: with the labels `timed j` the current has the Euclidean matrices of the lattice identity, and one common factor. -/
theorem flow_eq (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (α μ : Fin 4) :
    flow j z y α μ = (-I) • ∑ ρ, ∑ σ, ∑ s, structures z y μ ρ σ α s • timed j (unit (.strength ρ σ s)) := by
  have ht : ∀ l : Field, timed j (unit l) = timeFactor l • j (unit l) := by
    intro l
    rw [timed, LinearMap.comp_apply, ← map_smul]
    congr 1
    funext m
    by_cases hm : m = l
    · subst hm; simp [unit]
    · simp [unit, hm]
  have hg : ∀ ν, diracGamma ν = (if ν = 3 then 1 else I : ℂ) • gamma ν := by
    intro ν; by_cases hν : ν = 3 <;> simp [diracGamma, hν]
  simp only [flow, current, map_sum, map_smul, Finset.smul_sum, ht, smul_smul]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [hg, structures, timeFactor, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_eq_mul]
  generalize (gamma ρ * gamma σ * gamma μ) α s = A
  generalize (gamma μ * gamma ρ * gamma σ) α s = C
  have h2 : I * I = -1 := I_mul_I
  split_ifs <;> first | ring1 | linear_combination (I * (z * A + y * C)) * h2

/-- **The clause `LabelLaws.conserved` for the data of `OneLatticeInputs`**, from the breaking at each large period. No clause of `X.laws` but `derivative` is used. -/
theorem OneLatticeInputs.conserved_of_breaking (X : OneLatticeInputs) (h : TargetCutoffs) (g : FirstFromCutoff) (e : ConservedFromBreaking) (q : ConservedFromPeriods) (a b zz yy : ℕ → ℕ → Fin 4 → ℂ)
    (hs : ∀ m, SmoothFields (X.F m)) (hn : ∀ m, NearFields (X.F m) (X.p m))
    (hr : ∀ᶠ m in atTop, CurrentRead X.o (X.p m) X.c (X.β m) (X.N m) (X.F m) X.j X.z X.y (zz m) (yy m))
    (hb : ∀ᶠ m in atTop, BreakingVanishes X.o (X.p m) X.cutoff (X.β m) (X.N m) (X.F m) (a m) (b m) (zz m) (yy m)) :
    ∀ α, IsNull (pointsOf X.W) (∑ μ, (if μ = 3 then I else 1 : ℂ) • X.d μ (X.j (current X.z X.y μ α))) := by
  refine q X.V X.o X.o' X.j X.p X.C X.W X.d X.z X.y (X.periodic h g) X.words X.labels X.laws.derivative ?_
  filter_upwards [hr, hb] with m hr hb
  exact e X.V X.o X.j (X.p m) X.c X.cutoff (X.β m) (X.N m) (X.F m) (X.C m) X.z X.y (a m) (b m) (zz m) (yy m) (X.period m) (X.sites m) (X.cutoffs m) (hs m) (hn m) hr hb

end
end TargetReconstruction
