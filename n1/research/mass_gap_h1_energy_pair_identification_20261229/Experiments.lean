import EnergyPair.Criterion
import EnergyPair.Convergence

/-!
# A test on the compact products themselves

The scalar condition uses ordinary Euclidean words, their integer time
shifts, the two point labels for the proposed local term and one
simultaneous shrinking family of the actual ordered product. No unknown
limiting matrix or candidate remainder is among its inputs.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Polynomial
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {ι : Type}

def experimentBound (D : Mat ι) (N : ℕ → Mat ι) (i j : ι) (m : ℕ) (b : ℝ) : Prop :=
  ∃ P : ℕ → ℝ[X], approximates m P ∧
    measuredBounds (fun n => discrepancy D (N n) i j) (wordTimes D P) b

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ : Type} [Group Λ] [TopologicalSpace Λ]
    (Z : ContinuumSector J Λ ι)

theorem experiment_iff {N : ℕ → Mat ι} {M : Mat ι}
    (h : ∀ l k, Tendsto (fun n => N n l k) atTop (𝓝 (M l k)))
    (i j : ι) (m : ℕ) (b : ℝ) :
    experimentBound (gram Z) N i j m b ↔ matrixBound (gram Z) M i j m b := by
  have lim (l k : Word ι) :
      Tendsto (fun n => discrepancy (gram Z) (N n) i j l k) atTop
        (𝓝 (discrepancy (gram Z) M i j l k)) :=
    (h l k).sub_const _
  unfold experimentBound matrixBound
  exact exists_congr fun P =>
    and_congr_right fun hp => varying_iff lim (times_limit Z hp) b

variable {Z} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} (C : MultipletChart Z F)
    {x y : Spatial} {p q : Bool} {u v a : V} {r σ b : ℝ} {m : ℕ}

def capture (Z : ContinuumSector J Λ ι) (A : ℕ → CoreField J.resolution.smooth)
    (n : ℕ) : Mat ι :=
  fun l k => ⟪(J.buffered (Z.euclideanWord l) : H),
    ((A n).act (J.buffered (Z.euclideanWord k)) : H)⟫_ℂ

theorem sampled_iff {A : ℕ → CoreField J.resolution.smooth} {P : ℝ → H →L[ℂ] H}
    (w : Sampled A P) (a : V) (m : ℕ) (b : ℝ) :
    experimentBound (gram Z) (capture Z A) (C.label false a) (C.label true a) m b ↔
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c → P c - C.full a c = J.restore m R c := by
  obtain ⟨⟨k,K,g⟩,lim⟩ := w
  let M : Mat ι := fun l i => ⟪Z.euclideanWord l,heatLimit J P (Z.euclideanWord i)⟫_ℂ
  have value (l i : Word ι) :
      Tendsto (fun n => capture Z A n l i) atTop (𝓝 (M l i)) :=
    (entry_limit (product_limit g lim) _ _).congr'
      (Eventually.of_forall fun n => product_entry J (A n) _ _)
  exact (experiment_iff Z value _ _ _ _).trans (measured_criterion C g lim value a m b)

def observations (C : MultipletChart Z F) (p q : Bool) (u v : V)
    (x y : Spatial) (r : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) : Mat ι :=
  fun l k => ⟪(J.buffered (Z.euclideanWord l) : H),
    ((compactField C p u (r • x) (shortBump hσ n)).act
      ((compactField C q v (r • y) (shortBump hσ n)).act
        (J.buffered (Z.euclideanWord k))) : H)⟫_ℂ

theorem experiments_iff (hu : SingleParity F p u) (hv : SingleParity F q v)
    (hσ : 0 < σ) {φ : ContDiffBump (0:ℝ)} (hs : 6*(σ+φ.rOut) < ‖r • y - r • x‖)
    (a : V) (m : ℕ) (b : ℝ) :
    experimentBound (gram Z) (observations C p q u v x y r hσ)
      (C.label false a) (C.label true a) m b ↔
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c →
      C.linePair physicalUnit x y u v r c - C.full a c = J.restore m R c := by
  have eq : observations C p q u v x y r hσ = capture Z (ordered C hu hv hσ x y r) := by
    funext n l k
    rw [capture,ordered_compact]
    rfl
  rw [eq]
  exact sampled_iff C ⟨ordered_growth C hu hv hσ hs,ordered_limit C hu hv hσ hs⟩ a m b

def observedData (C : MultipletChart Z F) (x y : Spatial) (u v : V) (r : ℝ)
    (a : V) (m : ℕ) (b : ℝ) : Prop :=
  ∃ p q, SingleParity F p u ∧ SingleParity F q v ∧
    ∃ (σ : ℝ) (hσ : 0 < σ) (φ : ContDiffBump (0:ℝ)),
      6*(σ+φ.rOut) < ‖r • y - r • x‖ ∧
      experimentBound (gram Z) (observations C p q u v x y r hσ)
        (C.label false a) (C.label true a) m b

theorem observed_identification (h : observedData C x y u v r a m b) :
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c →
      C.linePair physicalUnit x y u v r c - C.full a c = J.restore m R c := by
  obtain ⟨p,q,hu,hv,σ,hσ,φ,hs,test⟩ := h
  exact (experiments_iff C hu hv hσ hs a m b).mp test

/-- All four parity contributions are added inside the measured scalar.
This is the test for general, possibly inhomogeneous, physical inputs. -/
def fullData (C : MultipletChart Z F) (x y : Spatial) (u v : V) (r : ℝ)
    (a : V) (m : ℕ) (b : ℝ) : Prop :=
  ∃ (σ : ℝ) (hσ : 0 < σ) (φ : ContDiffBump (0:ℝ)),
    6*(σ+φ.rOut) < ‖r • y - r • x‖ ∧
    experimentBound (gram Z) (capture Z (together C u v (r • x) (r • y) hσ))
      (C.label false a) (C.label true a) m b

theorem full_iff (hne : r • x ≠ r • y) (u v a : V) (m : ℕ) (b : ℝ) :
    fullData C x y u v r a m b ↔
    ∃! R : H →L[ℂ] H, ‖R‖ ≤ b ∧ ∀ c, 0 < c →
      C.linePair physicalUnit x y u v r c - C.full a c = J.restore m R c := by
  constructor
  · rintro ⟨σ,hσ,φ,hs,h⟩
    exact (sampled_iff C (sample_together C u v r hσ hs) a m b).mp h
  · intro h
    obtain ⟨s,hs,φ,hf⟩ := spaced_family hne
    exact ⟨s,hs,φ,hf,(sampled_iff C (sample_together C u v r hs hf) a m b).mpr h⟩

theorem full_windows (h : fullData C x y u v r a m b) :
    ∀ n, ‖J.dampedCut m (C.linePair physicalUnit x y u v r - C.full a) n‖ ≤ b := by
  obtain ⟨s,hs,φ,hf,test⟩ := h
  have w := sample_together C u v r hs hf
  exact (sampled_kernel C w a m b).mpr ((sampled_iff C w a m b).mp test)

theorem windows_iff (hne : r • x ≠ r • y) (u v a : V) (m : ℕ) (b : ℝ) :
    fullData C x y u v r a m b ↔
    ∀ n, ‖J.dampedCut m (C.linePair physicalUnit x y u v r - C.full a) n‖ ≤ b := by
  obtain ⟨s,hs,φ,hf⟩ := spaced_family hne
  exact (full_iff C hne u v a m b).trans
    (sampled_kernel C (sample_together C u v r hs hf) a m b).symm

#print axioms XuGap.EnergyPair.experimentBound
#print axioms XuGap.EnergyPair.experiment_iff
#print axioms XuGap.EnergyPair.capture
#print axioms XuGap.EnergyPair.sampled_iff
#print axioms XuGap.EnergyPair.observations
#print axioms XuGap.EnergyPair.experiments_iff
#print axioms XuGap.EnergyPair.observedData
#print axioms XuGap.EnergyPair.observed_identification
#print axioms XuGap.EnergyPair.fullData
#print axioms XuGap.EnergyPair.full_iff
#print axioms XuGap.EnergyPair.full_windows
#print axioms XuGap.EnergyPair.windows_iff

end XuGap.EnergyPair
