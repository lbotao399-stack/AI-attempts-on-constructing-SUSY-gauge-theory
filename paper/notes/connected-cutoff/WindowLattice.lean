import WindowSelection
import Paper.Target

/-! # Common limits of the actual lattice readings for all mixed fields

Only the exact sampling identity of Paper.Target enters. Pointwise bounds
on fixed compact tests replace absolute variation estimates. The free
index p can include a period and a choice of regulator. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 16000
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap
noncomputable section

section Single
variable (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : ℕ → SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field)

private def jointSites (k : ℕ) (n : ℕ) (x : Fin k → Lattice (N n)) :
    Fin k → Space := fun i => position (a n) (x i)

private def jointWeights (n : ℕ) (x : Fin k → Lattice (N n)) : ℂ :=
  (a n:ℂ)^(4*k) * expectation (β n) (w n) fun U =>
    (List.ofFn fun j => ∑ m, Z n (l j) m • latticeField (x j) U m).prod

private theorem window_lattice_eq (n : ℕ) (f : (Fin k → Space) → ℂ) :
    windowReading (jointSites N a k) (jointWeights N a β w Z l) n f =
      latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l f := by
  unfold windowReading jointSites jointWeights latticeCorrelation
  exact Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _

theorem lattice_window_regular (K : Set (Fin k → Space)) (n : ℕ) :
    WindowRegular K (latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l) := by
  rw [← funext (window_lattice_eq N a β w Z l n)]
  exact windowReading_regular _ _ K n

/-- Every pointwise cutoff limit on the complete compact test window
inherits the required continuity in coefficients. -/
theorem lattice_limit_regular {K : Set (Fin k → Space)} (hK : IsCompact K)
    (V : ((Fin k → Space) → ℂ) → ℂ)
    (hv : ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K →
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l f)
        atTop (𝓝 (V f))) : WindowRegular K V :=
  windowRegular_limit _ hK (lattice_window_regular N a β w Z l K) V hv

/-- Local finite order uniform in every cutoff, on one compact region.
A finite exceptional set in the input estimate may depend on the test. -/
theorem lattice_window_finite_order {K : Set (Fin k → Space)} (hK : IsCompact K)
    (hb : ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K → ∃ C : ℝ,
      ∀ᶠ n in atTop, ‖latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l f‖ ≤ C) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧
      ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K → ∀ D : ℝ, 0 ≤ D →
      (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l f‖ ≤ C * D := by
  exact window_finite_order _ hK (lattice_window_regular N a β w Z l K)
    (fun f hf => window_bound_of_eventual (hb f hf))

end Single

variable {ι : Type*} [Countable ι]
    (N : ι → ℕ → ℕ+) (a β : ι → ℕ → ℝ) (w : ι → ℕ → SU2 → ℝ)
    (Z : ι → ℕ → Matrix Field Field ℂ)

/-- The open test region may depend on the period and the word length.
The same cutoff subsequence works for every field label and test. -/
theorem lattice_window_subsequence
    (U : ι → (k : ℕ) → Set (Fin k → Space)) (hU : ∀ p k, IsOpen (U p k))
    (hb : ∀ p k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
      HasCompactSupport f → tsupport f ⊆ U p k → ∃ C : ℝ,
      ∀ᶠ n in atTop, ‖latticeCorrelation (N:=N p n) (a p n) (β p n) (w p n) (Z p n) l f‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ p k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
      HasCompactSupport f → tsupport f ⊆ U p k →
      ∃ z : ℂ, Tendsto (fun n => latticeCorrelation (N:=N p (φ n))
        (a p (φ n)) (β p (φ n)) (w p (φ n)) (Z p (φ n)) l f) atTop (𝓝 z) := by
  classical
  let I := ι × (Σ k : ℕ, Fin k → Field)
  let E (i : I) := Fin i.2.1 → Space
  let L (i : I) (n : ℕ) := latticeCorrelation (N:=N i.1 n)
    (a i.1 n) (β i.1 n) (w i.1 n) (Z i.1 n) i.2.2
  obtain ⟨φ,hφ,hp⟩ := window_open_subsequence E L
    (fun i => U i.1 i.2.1) (fun i => hU i.1 i.2.1)
    (fun i K _ _ => Eventually.of_forall (lattice_window_regular
      (N i.1) (a i.1) (β i.1) (w i.1) (Z i.1) i.2.2 K))
    (fun i => hb i.1 i.2.1 i.2.2)
  exact ⟨φ,hφ,fun p k l => hp (p,⟨k,l⟩)⟩

/-- Specialization to the exact time ordering of the target theorem. -/
theorem lattice_timeOrdered_subsequence
    (hb : ∀ p k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
      ∃ C : ℝ, ∀ᶠ n in atTop, ‖latticeCorrelation (N:=N p n)
        (a p n) (β p n) (w p n) (Z p n) l f‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ p k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
      ∃ z : ℂ, Tendsto (fun n => latticeCorrelation (N:=N p (φ n))
        (a p (φ n)) (β p (φ n)) (w p (φ n)) (Z p (φ n)) l f) atTop (𝓝 z) := by
  let U (k : ℕ) := {y : Fin k → Space | ∀ i j, i < j → y j 3 < y i 3}
  have ho (k : ℕ) : IsOpen (U k) := by
    simp only [U,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_lt (show Continuous (fun y : Fin k → Space => y j 3) by fun_prop)
          (show Continuous (fun y : Fin k → Space => y i 3) by fun_prop)
  obtain ⟨φ,hφ,h⟩ := lattice_window_subsequence N a β w Z (fun _ => U) (fun _ => ho)
    (fun p k l f hf hs => hb p k l f ⟨hf,hs⟩)
  exact ⟨φ,hφ,fun p k l f hf => h p k l f hf.1 hf.2⟩

/-- The off-diagonal version also permits equal times at distinct points. -/
theorem lattice_separated_subsequence
    (hb : ∀ p k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), HasCompactSupport f →
      (∀ y ∈ tsupport f, Function.Injective y) → ∃ C : ℝ, ∀ᶠ n in atTop,
      ‖latticeCorrelation (N:=N p n) (a p n) (β p n) (w p n) (Z p n) l f‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ p k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), HasCompactSupport f →
      (∀ y ∈ tsupport f, Function.Injective y) →
      ∃ z : ℂ, Tendsto (fun n => latticeCorrelation (N:=N p (φ n))
        (a p (φ n)) (β p (φ n)) (w p (φ n)) (Z p (φ n)) l f) atTop (𝓝 z) := by
  let U (k : ℕ) := {y : Fin k → Space | ∀ i j, i ≠ j → y i ≠ y j}
  have ho (k : ℕ) : IsOpen (U k) := by
    simp only [U,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  obtain ⟨φ,hφ,h⟩ := lattice_window_subsequence N a β w Z (fun _ => U) (fun _ => ho)
    (fun p k l f hf hs => hb p k l f hf
      (fun _ hy _ _ hij => by_contra fun hne => hs hy _ _ hne hij))
  exact ⟨φ,hφ,fun p k l f hf hs => h p k l f hf
    (fun y hy _ _ hne => (hs y hy).ne hne)⟩

end
end Paper.Occupied
