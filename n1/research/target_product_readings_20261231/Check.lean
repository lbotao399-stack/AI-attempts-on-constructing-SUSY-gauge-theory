import TargetProductReadings.CenteredRoot

/-! External checks of the reduction and of the finite-volume input in the target conventions. -/

namespace PhysicalReadingsAudit
open TargetReconstruction TargetReconstruction.UniformOrder Paper Filter MeasureTheory
open scoped Topology SchwartzMap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {N : ℕ+} (r : Regulator)

example {f : Fin k → Space → ℂ} :
    (∀ i, HasCompactSupport (f i)) →
    ∀ i, ∃ S : Finset Winding, ∀ x : Lattice r.size,
      coverRead (lengthOf r) (l i) (f i) (position r.mesh x) =
        ∑ n ∈ S, paritySign (l i) n * f i (moveBy (lengthOf r) n (position r.mesh x)) :=
  fun h i => covering_sum r.positive _ (h i)

example (f : Fin k → Space → ℂ) (m : Fin k → Winding) :
    physicalWord r c l (fun i y => f i (moveBy (lengthOf r) (m i) y)) =
      (∏ i, paritySign (l i) (m i)) * physicalWord r c l f :=
  physical_translate r c l f m

example (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N := N) β c (fun _ => 1) ≠ 0 :=
  partition_ne N β hc

example (a β : ℝ) (hc : IsCutoff c) (Z : Matrix Paper.Field Paper.Field ℂ)
    (f : Fin k → Space → ℂ) :
    Integrable (numerator β c (insertions (N := N) a Z l f)) (gaugeMeasure (N*2)) :=
  insertions_integrable a β hc Z l f

example (a β : ℝ) (hc : IsCutoff c) (Z : Matrix Paper.Field Paper.Field ℂ)
    (f : Fin k → Space → ℂ) :
    latticeCorrelation (N := N) a β c Z l (fun y => ∏ i, f i (y i)) =
      expectation (N := N) β c (fun U => (List.ofFn fun i =>
        ∑ x : Lattice N, ((a:ℂ)^4 * f i (position a x)) •
          ∑ m, Z (l i) m • latticeField x U m).prod) :=
  same_expectation a β hc Z l f

example (hp : Admissible c R) {b : Factors k} (hb : Cuts b) :
    (fun n => physicalWord (R n) c l (fun i => b i)) =ᶠ[atTop]
    (fun n => (R n).form c l (Boundary.tensor b)) :=
  reading_eq hp l hb

example (f : Fin k → Space → ℂ) (hw : wordSign l ≠ 1) :
    physicalWord r c l f = 0 := odd_physical r c l hw f

example (E : Euclidean o G) (H : TargetLabels o o' j) (hw : wordSign l ≠ 1)
    {y : Fin k → Space} (hy : Function.Injective y) :
    G k y (fun i => j (TargetReconstruction.unit (l i))) = 0 :=
  odd_points E H hw hy

example (p : ProductTests G j c R) {b : Factors k} (hb : Cuts b) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ n ξ,
      ‖observed R c l (Boundary.tensor b) n ξ‖ ≤ C * (1 + ‖ξ‖)^q :=
  p.polynomial l hb

example (E : Euclidean o G) :
    JointTests G j c R ↔ ProductTests G j c R := joint_iff_product E

example (E : Euclidean o G) (p : ProductTests G j c R) (f : 𝓢(Fin k → Space,ℂ))
    (hf : TimeOrdered f) :
    Tendsto (fun n => latticeCorrelation (N := (R n).size) (R n).mesh (R n).beta
      c (R n).Z l f) atTop (𝓝 (∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) *
        G k y fun i => j (TargetReconstruction.unit (l i)))) :=
  p.joint E k l f hf

example (E : Euclidean o G) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    ∃ R : ℕ → Regulator, Admissible c R ∧ ProductTests G j c R :=
  product_iff E

example (E : Euclidean o G) (H : TargetLabels o o' j) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    ∃ R : ℕ → Regulator, Admissible c R ∧ RelativeReads 1 G j c R :=
  relative_iff E H

example (hc : IsCutoff c) (b : Factors k) (z : ℂ) (ε : ℝ) :
    dist (physicalWord r c l (fun i => b i)) z < ε ↔
      ‖markedIntegral r c l b - z * vacuumIntegral r c‖ < ε * ‖vacuumIntegral r c‖ :=
  relative_error r hc l b z ε

example :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ, ∀ (β : ℕ → ℝ)
      (Z : ℕ → Matrix Paper.Field Paper.Field ℂ), Tendsto β atTop atTop →
      (∀ n i j, ¬ (i.fermionic ↔ j.fermionic) → Z n i j = 0) →
      ∃ R : ℕ → Regulator, Admissible c R ∧ CenteredPath c R ∧
        ∀ n, (R n).size = familySize B n ∧ (R n).mesh = 1 / ((n:ℝ)+1) ∧
          (R n).beta = β n ∧ (R n).Z = Z n :=
  centered_families

example (hp : Admissible c R) (hs : CenteredPath c R) (E : Euclidean o G)
    (H : TargetLabels o o' j) :
    JointTests G j c R ↔
      (∀ u : Bool, G 1 0 (fun _ => j (TargetReconstruction.unit (.bilinear u))) = 0) ∧
      RelativeReads 2 G j c R :=
  centered_iff hp hs E H

example (hp : Admissible c R) (hs : CenteredPath c R) (E : Euclidean o G)
    (H : TargetLabels o o' j) (h₀ : CenteredPoints G j) (h : RelativeReads 2 G j c R) :
    LatticeLimit G j c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) :=
  centered_limit hp hs E H h₀ h

example {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (hp : Admissible c R) (hs : CenteredPath c R)
    (h₀ : CenteredPoints G j) (p : RelativeReads 2 G j c R)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  centered_root span hp hs h₀ p E H laws flux h

end PhysicalReadingsAudit
