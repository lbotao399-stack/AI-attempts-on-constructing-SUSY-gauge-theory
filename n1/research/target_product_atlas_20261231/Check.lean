import TargetProductAtlas.TableRoot
import TargetProductAtlas.Distributions

/-! Check the countable product-table identification and compactly supported limit distributions. -/

namespace ProductAtlasClient
open TargetReconstruction TargetReconstruction.UniformOrder TargetReconstruction.Cells Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
variable {P : Path c N a β Z}

example : Countable ReadingIndex := countable_index

example {u : Factors k} (hu : Cuts u) :
    ∃ p : RegionCode k, InBox u (blocks p.val) :=
  covers_factor hu

example (h : ProductLimits G j c N a β Z) :
    TableLimit G j c N a β Z :=
  h.samples

example (h : MarkedErrors G j P) : MarkedTable G j P :=
  h.samples

example (h : MarkedTable G j P) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    (l : Fin k → Paper.Field) (p : RegionCode k) (i : SlotTable k) :
    Close (latticeForm c N a β Z l) (Boundary.tensor (sample p i))
      (target G j l (Boundary.tensor (sample p i))) :=
  h.close hs E H h₀ l p i

example (h : MarkedTable G j P) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (B : BoundedProducts c (depths φ N) (depths φ a) (depths φ β) (depths φ Z)) :
    TableLimit G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) :=
  h.along hs E H h₀ hφ B

example (h : TableLimit G j c N a β Z) (E : Euclidean o G)
    (B : BoundedProducts c N a β Z) (l : Fin k → Paper.Field) (p : RegionCode k)
    (u : Inputs (blocks p.val)) :
    Tendsto (fun m => capReading (latticeForm c N a β Z l) m (vals u)) atTop
      (𝓝 (target G j l (Boundary.tensor (vals u)))) :=
  h.box E B l p u

example (h : TableLimit G j c N a β Z) (E : Euclidean o G)
    (B : BoundedProducts c N a β Z) : ProductLimits G j c N a β Z :=
  h.limits E B

example (P : Path c N a β Z) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j)
    (B : MarkedOrders P) (h : EvenComparison P) (r : MarkedTable G j P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LatticeLimit G j c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) :=
  table_result P hs E H h₀ B h r

example {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (P : Path c N a β Z) (hs : CenteredRows N c)
    (h₀ : CenteredPoints G j) (B : MarkedOrders P) (hc : EvenComparison P)
    (p : MarkedTable G j P)
    (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (h : ShortDistance o G j) :
    SuperYangMills :=
  table_root span P hs h₀ B hc p E H laws flux h

example (B : BoundedProducts c N a β Z) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ AllCaps c N a β Z g :=
  compact_products B

example (p : ProductEstimates c N a β Z) (B : BoundedProducts c N a β Z) :
    JointBudget c N a β Z :=
  joint_budget p B

example (p : ProductEstimates c N a β Z) (B : BoundedProducts c N a β Z) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ JointPairings c N a β Z g :=
  joint_outer p B

example (P : Path c N a β Z) (hs : CenteredRows N c)
    (B : MarkedOrders P) (h : EvenComparison P) :
    ∃ φ g : ℕ → ℕ, StrictMono φ ∧ StrictMono g ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      JointBudget c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      JointPairings c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) g :=
  common_selection P hs B h

example {A : ArrayForm (Sites k)} {g : ℕ → ℕ} {f b : TestSpace (Sites k)}
    (hg : StrictMono g) (hf : HasPairing A g f) (hb : HasPairing A g b) :
    pairingValue A g (f + b) = pairingValue A g f + pairingValue A g b :=
  pairing_add hg hf hb

example {A : ArrayForm (Sites k)} {g : ℕ → ℕ} {f : TestSpace (Sites k)}
    (hg : StrictMono g) (z : ℂ) (hf : HasPairing A g f) :
    pairingValue A g (z • f) = z • pairingValue A g f :=
  pairing_smul hg z hf

example {A : ArrayForm (Sites k)} {g : ℕ → ℕ} {K : Set (Sites k)}
    (hg : StrictMono g) (h : ∀ f ∈ testsOn K, HasPairing A g f)
    (hb : UniformBound A K) : Continuous (localPairing A g hg h) :=
  continuous_pairing hg h hb

example {A : ArrayForm (Sites k)} {g : ℕ → ℕ} {K J : Set (Sites k)}
    {T : supportModule K →L[ℂ] ℂ} {U : supportModule J →L[ℂ] ℂ}
    (hT : ∀ f, T f = pairingValue A g f.val) (hU : ∀ f, U f = pairingValue A g f.val)
    (f : TestSpace (Sites k)) (hf : f ∈ testsOn K) (hf' : f ∈ testsOn J) :
    T ⟨f, hf⟩ = U ⟨f, hf'⟩ :=
  overlap_pairing hT hU f hf hf'

example {g : ℕ → ℕ} (hg : StrictMono g) (B : JointBudget c N a β Z)
    (h : JointPairings c N a β Z g) : CompactDistributions c N a β Z g :=
  distributions_of_joint hg B h

example (P : Path c N a β Z) (hs : CenteredRows N c)
    (B : MarkedOrders P) (h : EvenComparison P) :
    ∃ φ g : ℕ → ℕ, StrictMono φ ∧ StrictMono g ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      JointBudget c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      CompactDistributions c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) g :=
  select_distributions P hs B h

end ProductAtlasClient
