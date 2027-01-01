import TargetReconstruction.Statements.OneLattice

/-!
# Right angles on the lattice of `Paper.Target`: statements (Step 17)

The clause `TurnLaws.rotation` says that the correlations at a fixed period, after the cutoff limit, do not change when all fields are turned by a right angle. On the lattice of `Paper.Target` this is not exact at a finite cutoff. This file
separates the exact part from the part that has to be estimated. **Nothing is proved here**, except for two short consequences at the end.

**The exact part.** Let `e_i ↦ e_j`, `e_j ↦ -e_i`, and let the other axes be fixed. `quarterLinks` turns the links and `quarterGluino` turns the gluino, with the spin matrix `(1 + γ_i γ_j)/√2` and the sign of the seam. This change of variables keeps
the expectation value of `Paper.Target`, for each function of the links and the gluino (`TurnExpectation`). The number of sites may be even or odd, and no translation is needed.

**The part that has to be estimated.** For one local field `v` the *defect* is: the field with the turned label, minus the turned field. `RotationFromDefect` says: if at a fixed period each word in which *one* factor is a defect tends to zero with the cutoff,
then `TurnLaws.rotation` holds. No rate is asked, only words with separate supports occur, and of the other factors those on the left have turned labels and those on the right are turned fields; so the sum over the
factors telescopes. Only the twelve turns in the coordinate planes are asked; all other right angles are products of them.

**The defect of the fields of the target** (`TargetDefect`). It is explicit, and it has two parts.
* `D Z - Z D`, where `D` is the matrix of the turn on the labels and `Z` the renormalization. If `Z` commutes with the turns, this part is zero (`targetDefect_of_commute`). **This is not a hypothesis.** The notes do not supply it: they read `Z` from the
  forward plaquette, which is not symmetric.
* `Z` times `cornerDefect`. The turn maps the forward plaquette at a site to another plaquette at the same corner. This plaquette, moved back by one link, is compared with the forward plaquette. The bilinears have no such part; they turn exactly.

**What the hypothesis needs.** That words with one defect tend to zero is an estimate. Upstream's packet 211 (§§3, 4) has a paper argument for the target labels at a fixed period. It compares whole words, turned and not turned,
and replaces one factor after the other by a symmetric reference; the words here, with one defect and turned fields to its right, need the same comparison for such mixed words. With a reference field that turns exactly, a defect is a difference of two
residuals (field minus reference), one of them turned; so a word with one defect is a difference of two words with one residual each. The argument is not in Lean, and it is not claimed here. For labels beyond the target one may choose fields that turn exactly, for example averages over the group of the right angles; their defect is zero.

**No circle.** Only the change of variables at a finite cutoff is used: no cone, no smooth functions, no rotation by other angles. The clauses `star_star` and `star_rot` of `TurnLaws` do not follow from this file.

The signs were checked numerically before the text was fixed, for `N = 1, 2, 3` and random links: the weight of the gluino (with the overlap operator), the lift `QuarterLift`, the matrix of the turn on the labels, and `cornerDefect`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## The turn of the lattice -/

/-- The site `x`, turned: `e_i ↦ e_j`, `e_j ↦ -e_i`. -/
def quarterSite {N : ℕ+} (i j : Fin 4) (x : Lattice N) : Lattice N := fun k => if k = j then x i else if k = i then -x j else x k

/-- The same turn on the lattice of the links, about the point `(1,1,1,1)`, which is the gluino site zero. So `quarterFine (fineSite x) = fineSite (quarterSite x)`. -/
def quarterFine {N : ℕ+} (i j : Fin 4) (y : Paper.Lattice (N*2)) : Paper.Lattice (N*2) := fun k => if k = j then y i else if k = i then 2 - y j else y k

/-- The turned links. A link in the direction `j` comes from a link in the direction `-e_i`. -/
def quarterLinks {N : ℕ+} (i j : Fin 4) (U : GaugeField (N*2)) : GaugeField (N*2) := fun e =>
  if e.2 = j then (U (quarterFine i j (e.1 + unitStep j), i))⁻¹ else U (quarterFine i j e.1, if e.2 = i then j else e.2)

/-- The spin matrix of the turn. -/
def quarterSpin (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (1 + gamma i * gamma j)

/-- The turn of the coordinate `x j ↦ -x j` maps the seam to itself only if the number of sites is odd. For an even number, the sites at the seam get a sign. -/
def AtQuarterSeam {N : ℕ+} (j : Fin 4) (x : Lattice N) : Prop := Even N.val ∧ AtSeam j x

open Classical in
/-- The turned gluino: the component `(x, α, a)` goes to the site `quarterSite x`, with `quarterSpin` and the sign of the seam. -/
def quarterGluino {N : ℕ+} (i j : Fin 4) : Grassmann N →ₐ[ℂ] Grassmann N :=
  ExteriorAlgebra.map (∑ p : Component N, ∑ β : Fin 4,
    (LinearMap.proj (R := ℂ) (φ := fun _ : Component N => ℂ) p).smulRight
      (((if AtQuarterSeam j p.1 then -1 else 1) * quarterSpin i j p.2.1 β : ℂ) • (Pi.single (quarterSite i j p.1, β, p.2.2) 1 : Component N → ℂ)))

/-- `(A,B)` is the lift of the turn: on spinors it acts by `quarterSpin`. The other lift is `(-A,-B)`. -/
def QuarterLift (i j : Fin 4) (A B : SL2) : Prop :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A⁻¹).val 0 0 B.valᵀ) = quarterSpin i j

/-! ## The defect -/

/-- **The defect of a smeared field**: the field with the turned label and the turned test function `f'`, minus the turned field. -/
def SiteFields.turnDefect {o : Ops V} {N : ℕ+} (F : SiteFields o N) (d : ℝ) (i j : Fin 4) (A B : SL2) (v : V) (f f' : Test) (U : GaugeField (N*2)) : Grassmann N :=
  F.smeared d (o.rot (A,B) v) f' U - quarterGluino i j (F.smeared d v f (quarterLinks i j U))

open Classical in
/-- The defect of a field at one site. A fermionic label gets a sign at the seam. -/
def SiteFields.siteDefect {o : Ops V} {N : ℕ+} (F : SiteFields o N) (i j : Fin 4) (A B : SL2) (v : V) (x : Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  F.φ (o.rot (A,B) (if AtQuarterSeam j x then o.par v else v)) (quarterSite i j x) U - quarterGluino i j (F.φ v x (quarterLinks i j U))

/-- **Each word with one defect tends to zero** with the cutoff, at the fixed period `d`. The word is `u, (v,f), u'`. The factors before the defect have turned labels and turned test functions (`t`); those after it are turned fields. -/
def DefectsVanish (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) : Prop :=
  ∀ i j, i ≠ j → ∀ A B : SL2, QuarterLift i j A B → ∀ (u u' t : Word V) (v : V) (f f' : Test), Separate d (u ++ (v,f) :: u') → Turned o A B u t →
    (∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → f' x' = f x) →
    Tendsto (fun n => expectation (β n) c fun U => (t.map fun e => (F n).smeared d e.1 e.2 U).prod * (F n).turnDefect d i j A B v f f' U *
      quarterGluino i j (u'.map fun e => (F n).smeared d e.1 e.2 (quarterLinks i j U)).prod) atTop (𝓝 0)

/-! ## The defect of the fields of the target -/

/-- The matrix of the turn on the labels of the target, with their time factors (`timed`). For a turn its entries for the field strength are those of a real rotation, times `quarterSpin`. -/
def turnMatrix (o' : Ops (Field → ℂ)) (A B : SL2) : Matrix Field Field ℂ := fun l k => timeFactor l * o'.rot (A,B) (unit l) k / timeFactor k

/-- The field strength at the gluino site `y`, from the plaquette that is turned into the forward plaquette: it starts one link behind, in the direction `i`, and it is moved back by this link. The value of the forward plaquette is subtracted. -/
def cornerStrength {N : ℕ+} (i : Fin 4) (U : GaugeField (N*2)) (y : Lattice N) (ρ σ : Fin 4) (a : Fin 3) : ℂ :=
  let z := fineSite y - unitStep i
  trace (pauli a * ((U (z,i))⁻¹ * plaquette U z ρ σ * U (z,i)).val) / (2*I) - fieldStrength U y ρ σ a

/-- **The defect of the forward plaquette.** It is zero for the bilinears, and for a field strength without the direction `j`. -/
def cornerDefect {N : ℕ+} (i j : Fin 4) (y : Lattice N) (U : GaugeField (N*2)) : Field → Grassmann N
  | .bilinear _ => 0
  | .strength ρ σ α => if ρ ≠ σ ∧ (ρ = j ∨ σ = j) then
      -∑ a, ∑ β, (cornerStrength i U y (Equiv.swap i j ρ) (Equiv.swap i j σ) a * quarterSpin i j α β) • gluino (y,β,a) else 0

/-! ## The statements -/

/-- **The turn keeps the expectation value**, for each function `X` of the links and the gluino. -/
def TurnExpectation : Prop :=
  ∀ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ), IsCutoff c → ∀ i j, i ≠ j → ∀ X : GaugeField (N*2) → Grassmann N,
    expectation β c (fun U => quarterGluino i j (X (quarterLinks i j U))) = expectation β c X

/-- **The clause `TurnLaws.rotation` from defects that tend to zero.** For all labels, at one period. -/
def RotationFromDefect : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ),
    0 < d → IsCutoff c → (∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) → DefectsVanish o d c β N F →
    ∀ A B : SL2, RightAngle A B → ∀ w w' : Word V, Separate d w → Turned o A B w w' → S w' = S w

/-- **The defect of a smeared field is the sum of the defects at the sites.** So a field whose defect is zero at each site has the defect zero. -/
def DefectAtSites : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (N : ℕ+) (F : SiteFields o N) (d : ℝ), 0 < d → ∀ i j, i ≠ j → ∀ A B : SL2, QuarterLift i j A B → ∀ (v : V) (f f' : Test),
    (∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → f' x' = f x) → ∀ U,
    F.turnDefect d i j A B v f f' U = ∑ x : Lattice N, ((d / N : ℝ) : ℂ)^4 •
      (wrapped d true f (position (d / N) x) • F.siteDefect i j A B v x U + wrapped d false f (position (d / N) x) • F.siteDefect i j A B (o.par v) x U)

open Classical in
/-- **The defect of the fields of the target**: the commutator of `Z` with the turn, and `Z` times the defect of the forward plaquette. This is an identity at each cutoff. -/
def TargetDefect : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (e : (Field → ℂ) →ₗ[ℂ] V) (N : ℕ+) (F : SiteFields o N) (Z : Matrix Field Field ℂ),
    ForTarget o' → (∀ g v, e (o'.rot g v) = o.rot g (e v)) → F.IsTarget (timed e) Z → (∀ l m, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0) →
    ∀ i j, i ≠ j → ∀ A B : SL2, QuarterLift i j A B → ∀ l x U,
      F.siteDefect i j A B (timed e (unit l)) x U = (if AtQuarterSeam j x ∧ l.fermionic then -1 else 1 : ℂ) •
        (∑ m, (turnMatrix o' A B * Z - Z * turnMatrix o' A B) l m • latticeField (quarterSite i j x) U m - ∑ m, Z l m • cornerDefect i j (quarterSite i j x) U m)

/-! ## Two consequences -/

open Classical in
/-- If `Z` commutes with the turn, only the defect of the forward plaquette stays. -/
theorem targetDefect_of_commute (h : TargetDefect) {o : Ops V} {o' : Ops (Field → ℂ)} {e : (Field → ℂ) →ₗ[ℂ] V} {N : ℕ+} (F : SiteFields o N) {Z : Matrix Field Field ℂ}
    (ht : ForTarget o') (he : ∀ g v, e (o'.rot g v) = o.rot g (e v)) (hF : F.IsTarget (timed e) Z) (hZ : ∀ l m, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0)
    {i j : Fin 4} (ne : i ≠ j) {A B : SL2} (q : QuarterLift i j A B) (comm : turnMatrix o' A B * Z = Z * turnMatrix o' A B) (l x U) :
    F.siteDefect i j A B (timed e (unit l)) x U =
      -((if AtQuarterSeam j x ∧ l.fermionic then -1 else 1 : ℂ) • ∑ m, Z l m • cornerDefect i j (quarterSite i j x) U m) := by
  rw [h V o o' e N F Z ht he hF hZ i j ne A B q l x U,comm,sub_self]
  simp

/-- The clause `turns` of `OneLatticeInputs`, for one period. The two clauses on the adjoint labels are asked. -/
theorem turnLaws_of_defects (h : RotationFromDefect) {o : Ops V} {d : ℝ} {c : SU2 → ℝ} {β : ℕ → ℝ} {N : ℕ → ℕ+} (F : ∀ n, SiteFields o (N n)) {S : Word V → ℂ}
    (hd : 0 < d) (hc : IsCutoff c) (hS : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) (hF : DefectsVanish o d c β N F)
    (s : ∀ v, NullAt d S (o.star (o.star v) - v))
    (r : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, NullAt d S (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))) : TurnLaws o d S where
  rotation := h V o d c β N F S hd hc hS hF
  star_star := s
  star_rot := r

end
end TargetReconstruction
