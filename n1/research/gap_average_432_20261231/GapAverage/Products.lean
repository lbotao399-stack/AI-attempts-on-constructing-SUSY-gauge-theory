import GapAverage.Words
import TargetReconstruction.ProductInputs

/-!
# The mass gap beside the present list of what is left for the target

`CoreInputs` is the list with the bounds `ArrayCore.Products`. It asks for the data `LimitData` in its clause `energy`: for every limit `S` of the cutoffs and `W` of the periods there is a number `ℓ`, the limit of
the energies along a subsequence `t` of the periods, and the data exist if `ℓ ≤ 0`. The clauses `GapClauses` of the mass gap speak about the same data. So they are asked in the same place and not for any other limit:
only along the subsequences that `arrays` allows, and only if `ℓ ≤ 0`.

**No clause is new, and none is proved here.** This is `GapFromOpen` for the present list. There the clauses are asked for every limit of one array, here `ℓ ≤ 0` may be used. `oneLattice_of_products` is the argument of
`TargetReconstruction.Products.root` with the data visible.

`Gap a` implies the clause `energy` of the same array, so the list names the limit data twice; a second copy of `ArrayCore` would avoid this.
-/

noncomputable section
open Complex Filter Matrix MeasureTheory Set
open TargetReconstruction
open scoped Topology ComplexConjugate

namespace GapAverage

/-- **OPEN, not proved.** The clause `energy` of the array with `GapClauses` for the same data: where `energy` asks for `LimitData`, this asks for `LimitData` with the clauses of the gap. -/
def Gap {c : Paper.SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (a : ArrayCore c p N β e) : Prop :=
  ∀ (X : RawArray p N a.Z) ι, IsBare X a.mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
      (ℓ ≤ 0 → ∃ Y : LimitData X W, Nonempty (GapClauses Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y))

/-- **The mass gap from the present list for the target and the clauses of the gap**, both for the limits that the list allows. Conditional: the clauses of `CoreInputs`, `Products` and `Gap` are not proved. `AuxiliaryPositive` is proved in `Auxiliary/Positive.lean`. -/
def GapFromProducts : Prop :=
  AuxiliaryPositive → Nonempty (CoreInputs fun a => a.Products ∧ Gap a) → GapFromTarget.SuperYangMillsWithGap

/-! ## The composition -/

/-- The inputs on one lattice from one array with `ProductBounds`, with the data of one limit. Compare `TargetReconstruction.Products.root`. -/
theorem oneLattice_of_products {c : Paper.SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} (X : RawArray p N Z)
    (cutoff : Paper.IsCutoff c) (period : ∀ m, 0 < p m) (periods : Tendsto p atTop atTop) (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (coupling : ∀ m, Tendsto (β m) atTop atTop)
    (blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) (words : X.Bounded c β) (products : ProductBounds c p N β Z)
    (laws : ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S)
    (rest : ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W → ∃ Y : LimitData X W, Nonempty (GapClauses Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y)) :
    ∃ A : OneLatticeInputs, Nonempty (GapClauses A.o (pointsOf A.W) A.j A.d A.δ A.z A.y) := by
  obtain ⟨φ, ψ, S, W, hφ, hψ, hS, hW⟩ := limitsFromBounds c p N β Z X cutoff period sites periods cells words laws
  obtain ⟨Y, g⟩ := rest φ ψ S W hφ hψ hS hW
  have ss : ∀ v, Y.o.star (Y.o.star v) = v := fun v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.star, ← Y.star, smul_smul, X.θ_sq, one_smul]
  have sr : ∀ A B A' B' : SL2, RightAngle A B → TargetReconstruction.IsConj B A' → TargetReconstruction.IsConj A B' → ∀ v, Y.o.star (Y.o.rot (A,B) v) = Y.o.rot (A',B') (Y.o.star v) := fun A B A' B' h e e' v => by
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
    (products.thin hφ hψ).lattice (Products.euclidean P L hv Y.labels ha Y.flux) cutoff (fun m => period (ψ m)) hp hs (fun m => (coupling (ψ m)).comp hφ.tendsto_atTop)
      (fun m n => blocks (ψ m) (φ n))
      (convergesFromCutoffs Y.V Y.o Y.j c _ _ _ _ F C (pointsOf Y.W') cutoff hp hT hC (fun w hw => hv' w hw.disjoined ▸ hl w hw.disjoined) fun k v => (hsm k v).continuousOn)
  refine ⟨{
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
    turns := ht, remaining := hR, words := L, variation := hv, labels := Y.labels, laws := ha, flux := Y.flux, interaction := Y.interaction }, g⟩


/-- **The mass gap from the present list for the target and the clauses of the gap.** The selection is that of `rootFromProducts`. -/
theorem gapFromProducts : GapFromProducts := by
  rintro pos ⟨I⟩
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := Energy.selectionNoGrowth I.P.model I.estimates.good
  have window : volume I.P.model.window ≠ 0 := by
    have h0 := I.estimates.C₁
    have h1 := I.estimates.space
    change volume (Icc (I.P.lo + I.P.C₁) (I.P.hi - I.P.C₁)) ≠ 0
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict I.P.model.window)) := ae_neBot.2 fun h => window (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hI, hA, he, s, hs, B, hB⟩, hT⟩ := (all.and (I.arrays c q hc hq)).exists
  obtain ⟨t, v, ht, hv, A, Q, G⟩ := hT s hs (fun m => H (q (s m)) δ) (fun m => r (q (s m)) δ) (fun m => e (q (s m)) δ) B (fun m => (hA _).1) hB
  have hqs := (hq.comp (hs.comp hv)).tendsto_atTop
  have hct := (hc.comp ht).tendsto_atTop
  have cutoff := I.P.cutoff
  have period := fun m => I.P.period (q (s (v m)))
  have h1 : RightAngle (-1) (-1) := by
    have h : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    exact ⟨h, h, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
  obtain ⟨X, ι, hX⟩ := bareArray (fun m => I.P.p (q (s (v m)))) (fun m n => I.P.n (q (s (v m))) (c (t n))) A.Z A.mix A.blocks A.antisymmetric fun m n => A.turns m n _ _ h1
  obtain ⟨O, g⟩ := oneLattice_of_products X cutoff period (I.P.periods.comp hqs) (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hct)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) A.blocks (Q.1 X ι hX) Q.2
    (fun φ S hφ hS => ⟨rotationFromReference _ _ _ _ _ _ X ι cutoff period hX (referenceFromNull _ _ _ _ _ _ X ι A.ref cutoff period hX A.turns A.equivariant (A.null X ι hX)) φ S hφ hS,
      fun m => (A.comparison X ι hX m).elim fun C => reflectionFromComparison pos _ _ _ _ _ X m cutoff (period m) (hct.eventually (I.even _)) C φ S hφ hS, A.many X ι hX φ S hφ hS⟩)
    fun φ ψ S W hφ hψ hS hW => by
      obtain ⟨ℓ, u, hu, hℓ, h⟩ := G X ι hX φ ψ S W hφ hψ hS hW
      exact h (tendsto_nhds_unique hℓ ((he.comp (hs.comp hv).tendsto_atTop).comp (hψ.comp hu).tendsto_atTop)).le
  exact gapFromWords ⟨O.toWords targetCutoffs firstFromCutoff pointsFromWords convergesFromCutoffs, g⟩

end GapAverage
