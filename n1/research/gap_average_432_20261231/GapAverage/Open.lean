import GapAverage.Words
import TargetReconstruction.OneLattice
import TargetReconstruction.OpenInputs

/-!
# The mass gap beside the list of what is left for the target

`OpenInputs` does not assume that anything converges, so its last clause is asked for every limit `W`, and the labels and the variations are chosen after `W`. The clauses `GapClauses` of the mass
gap speak about the same data. So they are asked in the same place: for every limit there are data with the clauses of `LimitData` and those of `GapClauses`.

**No clause is new, and none is proved here.** On paper the notes give the clauses of `GapClauses` for each choice of the sequences, at vacuum energy zero, as for `LimitData`; the open leaves for them on #1686 are
stated for every selection of the subsequences too. `oneLattice` gives `OneLatticeInputs` with the data of one `LimitData`; it is the argument of `rootFromOpen_of` and `rootFromBounds_of` in one step, with
the data visible.
-/

noncomputable section
open Complex Filter Matrix
open TargetReconstruction
open scoped Topology ComplexConjugate

namespace GapAverage

/-- **The mass gap from what is left for the target and the clauses of the gap**, both for every limit. -/
def GapFromOpen : Prop :=
  (∃ I : OpenInputs, ∀ φ ψ S W, StrictMono φ → StrictMono ψ → I.X.CutoffLimit I.c I.β φ S → PeriodLimit ψ S W →
    ∃ Y : LimitData I.X W, Nonempty (GapClauses Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y)) → GapFromTarget.SuperYangMillsWithGap

/-- The inputs on one lattice with the data of one limit. -/
theorem oneLattice (I : OpenInputs) {φ ψ : ℕ → ℕ} {S : ℕ → Word I.X.R → ℂ} {W : Word I.X.R → ℂ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : I.X.CutoffLimit I.c I.β φ S) (hW : PeriodLimit ψ S W) (Y : LimitData I.X W) (g : GapClauses Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y) :
    ∃ A : OneLatticeInputs, Nonempty (GapClauses A.o (pointsOf A.W) A.j A.d A.δ A.z A.y) := by
  have ss : ∀ v, Y.o.star (Y.o.star v) = v := fun v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.star, ← Y.star, smul_smul, I.X.θ_sq, one_smul]
  have sr : ∀ A B A' B' : SL2, RightAngle A B → TargetReconstruction.IsConj B A' → TargetReconstruction.IsConj A B' → ∀ v, Y.o.star (Y.o.rot (A,B) v) = Y.o.rot (A',B') (Y.o.star v) := fun A B A' B' h e e' v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.rot A B h, ← Y.star, ← Y.star, ← Y.rot A' B' (h.swap e e'), smul_smul, smul_smul, I.X.θ_turn A B A' B' h e e']
  obtain ⟨σ, -, F, C, -, -, hT, hC, ht, hR, hw⟩ := fieldsFromRaw Y.V Y.o (timed Y.j) I.c _ _ _ _ ss sr (I.periods.comp hψ.tendsto_atTop)
    (I.cells.imp fun ℓ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩) (Y.raw hψ hS (I.laws φ S hφ hS))
  have P : PeriodicLaws Y.o (fun m => I.p (ψ m)) C := periodicLaws_of_parts
    (fun m => firstLaws_of_target targetCutoffs firstFromCutoff Y.o (F m) (I.period (ψ m)) I.cutoff ((I.sites (ψ m)).comp hφ.tendsto_atTop) (hC m)) ht hR
  have hl := hw Y.W' fun w h => (Y.limit w h).symm ▸ hW w h
  have L : WordLaws Y.W' C := ⟨hl, momentumFromLower Y.V Y.o Y.W' _ C P hl Y.M Y.momentum Y.approximated⟩
  have null (v : Y.V) (h : NullOn Y.W' Y.M v) : IsNull (pointsOf Y.W') v := (nullFromLower Y.V Y.o Y.W' _ C P L Y.M Y.approximated v h).2
  have con := fun α => null _ (Y.laws.conserved α)
  have h := algebraFromLower Y.V Y.o Y.o' Y.j Y.W' _ C Y.d Y.δ Y.z Y.y P L Y.labels Y.laws.derivative con Y.flux.flux Y.M Y.algebra Y.approximated
  refine ⟨{
    V := Y.V, o := Y.o, o' := Y.o', j := Y.j, d := Y.d, δ := Y.δ, z := Y.z, y := Y.y, w := Y.w, W := Y.W', c := I.c
    p := fun m => I.p (ψ m), N := fun m n => I.N (ψ m) (φ n), β := fun m n => I.β (ψ m) (φ n), Z := fun m n => I.Z (ψ m) (φ n)
    F := F, C := C, R := Y.R, n := Y.n
    countable := ?_
    cutoff := I.cutoff
    period := fun m => I.period (ψ m)
    sites := fun m => (I.sites (ψ m)).comp hφ.tendsto_atTop
    coupling := fun m => (I.coupling (ψ m)).comp hφ.tendsto_atTop
    blocks := fun m n => I.blocks (ψ m) (φ n)
    target := hT, cutoffs := hC
    bounded := fun k l K hK hK' => ?_
    turns := ht, remaining := hR
    words := L
    variation := ⟨fun μ ν => null _ (Y.variation.antisymmetric μ ν), Y.variation.spin, Y.variation.mean⟩
    labels := Y.labels
    laws := ⟨Y.laws.derivative, con, Y.laws.w_ne, fun α => null _ (Y.laws.upper α), fun α => null _ (Y.laws.lower α), h.algebra, h.algebra_zero⟩
    flux := Y.flux, interaction := Y.interaction }, ⟨g⟩⟩
  · obtain ⟨b, hb⟩ := I.X.countable
    refine ⟨Y.π ∘ b, ?_⟩
    rw [Set.range_comp, Submodule.span_image, hb, Submodule.map_top, LinearMap.range_eq_top.2 Y.onto]
  · obtain ⟨B, s, h⟩ := I.bounded k l K hK hK'
    exact ⟨B, s, (hψ.tendsto_atTop.eventually h).mono fun m h => hφ.tendsto_atTop.eventually h⟩

theorem gapFromOpen : GapFromOpen := by
  rintro ⟨I, H⟩
  obtain ⟨φ, ψ, S, W, hφ, hψ, hS, hW⟩ := limitsFromBounds I.c I.p I.N I.β I.Z I.X I.cutoff I.period I.sites I.periods I.cells I.words I.laws
  obtain ⟨Y, ⟨g⟩⟩ := H φ ψ S W hφ hψ hS hW
  obtain ⟨A, g'⟩ := oneLattice I hφ hψ hS hW Y g
  exact gapFromWords ⟨A.toWords targetCutoffs firstFromCutoff pointsFromWords convergesFromCutoffs, g'⟩

end GapAverage
