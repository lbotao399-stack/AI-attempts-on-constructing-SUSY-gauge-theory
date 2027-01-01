import TargetReconstruction.Statements.TurnDefect
import TargetReconstruction.TargetCutoffs.Nodes

/-!
# Right angles on the lattice of the target: the parts of the proof

Statements only. The parts are

* the clause on the correlations: `QuarterPoints`, `QuarterGenerate`, `QuarterSeparate`, `QuarterTame`, `QuarterStep`;
* the defect of the fields of the target: `LabelTurn`, `FieldTurn`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-- The turn of an observable. -/
def quarterObservable {N : ℕ+} (i j : Fin 4) (X : GaugeField (N*2) → Grassmann N) : GaugeField (N*2) → Grassmann N :=
  fun U => quarterGluino i j (X (quarterLinks i j U))

/-- The turn of a point. -/
def quarterPoint (i j : Fin 4) (y : Space) : Space := WithLp.toLp 2 fun k => if k = j then y i else if k = i then -y j else y k

/-! ## The correlations -/

def QuarterPoints : Prop :=
  ∀ i j, i ≠ j → ∀ A B : SL2, QuarterLift i j A B → ∀ y : Space, quaternion (quarterPoint i j y) = A.val * quaternion y * B.valᵀ

/-- The turns in the coordinate planes generate all right angles. -/
def QuarterGenerate : Prop :=
  ∀ P : SL2 → SL2 → Prop, P 1 1 → (∀ i j, i ≠ j → ∀ A B C D : SL2, QuarterLift i j C D → P A B → P (C * A) (D * B)) →
    ∀ A B : SL2, RightAngle A B → P A B

def QuarterSeparate : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (i j : Fin 4), i ≠ j → ∀ A B : SL2, QuarterLift i j A B →
    ∀ w w' : Word V, Separate d w → Turned o A B w w' → Separate d w'

def QuarterTame : Prop := ∀ (N : ℕ+) (i j : Fin 4) (X : GaugeField (N*2) → Grassmann N), Tame X → Tame (quarterObservable i j X)

/-- One turn in a coordinate plane: the sum over the factors telescopes. -/
def QuarterStep : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ),
    0 < d → IsCutoff c → (∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) → DefectsVanish o d c β N F →
    ∀ i j, i ≠ j → ∀ A B : SL2, QuarterLift i j A B → ∀ w w' : Word V, Separate d w → Turned o A B w w' → S w' = S w

/-! ## The fields of the target -/

/-- The turn of the axes, as a matrix with a sign. -/
def quarterSign (i j ρ ρ' : Fin 4) : ℂ := if ρ' = Equiv.swap i j ρ then (if ρ = j then -1 else 1) else 0

/-- The turn on the labels of the target. -/
def quarterLabel (i j : Fin 4) : Matrix Field Field ℂ
  | .bilinear u, .bilinear v => if u = v then 1 else 0
  | .strength ρ σ α, .strength ρ' σ' β => quarterSign i j ρ ρ' * quarterSign i j σ σ' * quarterSpin i j α β
  | _, _ => 0

/-- With the time factors, the action on the labels is the turn of the lattice. -/
def LabelTurn : Prop :=
  ∀ o' : Ops (Field → ℂ), ForTarget o' → ∀ i j, i ≠ j → ∀ A B : SL2, QuarterLift i j A B → turnMatrix o' A B = quarterLabel i j

open Classical in
/-- The turn of a field of the target. -/
def FieldTurn : Prop :=
  ∀ (N : ℕ+) (i j : Fin 4), i ≠ j → ∀ (x : Lattice N) (U : GaugeField (N*2)) (l : Field),
    quarterGluino i j (latticeField x (quarterLinks i j U) l) = (if AtQuarterSeam j x ∧ l.fermionic then -1 else 1 : ℂ) •
      (∑ m, quarterLabel i j l m • latticeField (quarterSite i j x) U m + cornerDefect i j (quarterSite i j x) U l)

end
end TargetReconstruction
