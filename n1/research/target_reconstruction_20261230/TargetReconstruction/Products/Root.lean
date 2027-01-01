import TargetReconstruction.Products.Euclidean
import TargetReconstruction.Products.Bounded
import TargetReconstruction.OpenInputs
import TargetReconstruction.OneLattice

/-! The root from one array with `ProductBounds` in place of `bounded`. Compare `rootFromBounds_of` and `OpenInputs.continuum`. -/

namespace TargetReconstruction.Products
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap
noncomputable section

theorem root {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ} (X : RawArray p N Z)
    (cutoff : IsCutoff c) (period : ∀ m, 0 < p m) (periods : Tendsto p atTop atTop) (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (coupling : ∀ m, Tendsto (β m) atTop atTop)
    (blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) (words : X.Bounded c β) (products : ProductBounds c p N β Z)
    (laws : ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S)
    (rest : ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W → Nonempty (LimitData X W)) : Paper.SuperYangMills := by
  obtain ⟨φ, ψ, S, W, hφ, hψ, hS, hW⟩ := limitsFromBounds c p N β Z X cutoff period sites periods cells words laws
  obtain ⟨Y⟩ := rest φ ψ S W hφ hψ hS hW
  have ss : ∀ v, Y.o.star (Y.o.star v) = v := fun v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.star, ← Y.star, smul_smul, X.θ_sq, one_smul]
  have sr : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, Y.o.star (Y.o.rot (A,B) v) = Y.o.rot (A',B') (Y.o.star v) := fun A B A' B' h e e' v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.rot A B h, ← Y.star, ← Y.star, ← Y.rot A' B' (h.swap e e'), smul_smul, smul_smul, X.θ_turn A B A' B' h e e']
  have hp := periods.comp hψ.tendsto_atTop
  obtain ⟨σ, -, F, C, -, -, hT, hC, ht, hR, hw⟩ := fieldsFromRaw Y.V Y.o (timed Y.j) c _ _ _ _ ss sr hp
    (cells.imp fun ℓ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩) (Y.raw hψ hS (laws φ S hφ hS))
  have hs := fun m => (sites (ψ m)).comp hφ.tendsto_atTop
  -- the laws at the periods and for the words
  have P : PeriodicLaws Y.o (fun m => p (ψ m)) C :=
    periodicLaws_of_parts (fun m => firstLaws_of_target targetCutoffs firstFromCutoff Y.o (F m) (period (ψ m)) cutoff (hs m) (hC m)) ht hR
  have hl := hw Y.W' fun w h => (Y.limit w h).symm ▸ hW w h
  have L : WordLaws Y.W' C := ⟨hl, momentumFromLower Y.V Y.o Y.W' _ C P hl Y.M Y.momentum Y.approximated⟩
  -- the laws beside all words
  have null (v : Y.V) (h : NullOn Y.W' Y.M v) : IsNull (pointsOf Y.W') v := (nullFromLower Y.V Y.o Y.W' _ C P L Y.M Y.approximated v h).2
  have con := fun α => null _ (Y.laws.conserved α)
  have h := algebraFromLower Y.V Y.o Y.o' Y.j Y.W' _ C Y.d Y.δ Y.z Y.y P L Y.labels Y.laws.derivative con Y.flux.flux Y.M Y.algebra Y.approximated
  have hv : VariationLaws Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y Y.R Y.n := ⟨fun μ ν => null _ (Y.variation.antisymmetric μ ν), Y.variation.spin, Y.variation.mean⟩
  have ha : LabelLaws (pointsOf Y.W') Y.j Y.d Y.δ (fun α => Y.o.adjointVariation (Y.δ α)) Y.z Y.y Y.w :=
    ⟨Y.laws.derivative, con, Y.laws.w_ne, fun α => null _ (Y.laws.upper α), fun α => null _ (Y.laws.lower α), h.algebra, h.algebra_zero⟩
  -- now, and not before, `LatticeLimit`
  obtain ⟨hsm, hv'⟩ := pointsFromWords Y.V Y.o Y.W' _ C P L
  have lim : LatticeLimit (pointsOf Y.W') Y.j c (fun m n => N (ψ m) (φ n)) (fun m n => p (ψ m) / N (ψ m) (φ n)) (fun m n => β (ψ m) (φ n)) (fun m n => Z (ψ m) (φ n)) :=
    (products.thin hφ hψ).lattice (euclidean P L hv Y.labels ha Y.flux) cutoff (fun m => period (ψ m)) hp hs (fun m => (coupling (ψ m)).comp hφ.tendsto_atTop)
      (fun m n => blocks (ψ m) (φ n))
      (convergesFromCutoffs Y.V Y.o Y.j c _ _ _ _ F C (pointsOf Y.W') cutoff hp hT hC (fun w hw => hv' w hw.disjoined ▸ hl w hw.disjoined) fun k v => (hsm k v).continuousOn)
  exact rootFromOneLattice ⟨{
    V := Y.V, o := Y.o, o' := Y.o', j := Y.j, d := Y.d, δ := Y.δ, z := Y.z, y := Y.y, w := Y.w, W := Y.W', c := c
    p := fun m => p (ψ m), N := fun m n => N (ψ m) (φ n), β := fun m n => β (ψ m) (φ n), Z := fun m n => Z (ψ m) (φ n)
    F := F, C := C, R := Y.R, n := Y.n
    countable := by
      obtain ⟨b, hb⟩ := X.countable
      refine ⟨Y.π ∘ b, ?_⟩
      rw [Set.range_comp, Submodule.span_image, hb, Submodule.map_top, LinearMap.range_eq_top.2 Y.onto]
    cutoff := cutoff
    period := fun m => period (ψ m)
    sites := hs
    coupling := lim.coupling
    blocks := lim.blocks
    target := hT, cutoffs := hC
    bounded := lim.bounded
    turns := ht, remaining := hR, words := L, variation := hv, labels := Y.labels, laws := ha, flux := Y.flux, interaction := Y.interaction }⟩

end
end TargetReconstruction.Products
