import Su2Weighted.PathMarks
import Su2Weighted.Separate

/-! All marked derivatives obey rank-free trace, operator and Hilbert–Schmidt estimates after arbitrary endpoint restrictions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {p k : ℕ} {t R K : ℝ}

theorem trace_cut {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ)
    (f : I → ℝ) (g : J → ℝ) {a : ℝ} (ha : ∀ i ∈ X, f i = a) (hb : ∀ j ∈ Y, g j = 0)
    (h : TraceBound (weight f g A) K) : TraceBound (cut X Y A) (K * Real.exp (-a)) := by
  rw [cut_weight X Y A f g ha hb]
  have hh := (h.restrict X Y).scale (Real.exp (-a))
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm] at hh

def MarkedDecay (U : Config p) (X : Finset (Site n)) (Y : Finset (Site l))
    (A : Config p → Matrix (Slot n) (Slot l) ℂ) (R K t : ℝ) (k : ℕ) : Prop :=
  ∀ L : List (Rotation p), L ≠ [] →
    TraceBound (cut (fibers X) (fibers Y) (original L A U))
      (K * loss R (L.map tangent) * Real.exp (-(t*k))) ∧
    hilbert (cut (fibers X) (fibers Y) (original L A U)) ≤
      K * loss R (L.map tangent) * Real.exp (-(t*k))

theorem marked_decay [NeZero n] [NeZero l] [NeZero p] (ht : 0 ≤ t)
    (ι : Site n → Site p) (κ : Site l → Site p)
    (X : Finset (Site n)) (Y : Finset (Site l)) (U : Config p)
    (A : Config p → Matrix (Slot n) (Slot l) ℂ)
    (hs : Apart k (X.image ι) (Y.image κ))
    (hw : ∀ f : Site p → ℝ, Slope t f → Physical U R K (slots (f ∘ ι)) (slots (f ∘ κ)) A) :
    MarkedDecay U X Y A R K t k := by
  let f := fun x => t * (distance k (Y.image κ) x : ℝ)
  intro L hl
  have h := (hw f (separator _ _ ht)).2 L hl
  have hb := trace_cut (fibers X) (fibers Y) _ _ _ (a:=t*k) (by
    intro i hi
    change t * (distance k (Y.image κ) (ι i.1) : ℝ) = _
    rw [dist_full hs (Finset.mem_image_of_mem _ (in_fiber.mp hi))]) (by
    intro j hj
    change t * (distance k (Y.image κ) (κ j.1) : ℝ) = _
    rw [dist_zero k _ (Finset.mem_image_of_mem _ (in_fiber.mp hj)),Nat.cast_zero,mul_zero]) h
  exact ⟨hb,hb.hs⟩

variable [NeZero n] {m M β : ℝ} {U : Config (n*3)}

theorem marked_average_decay (U : Config (n*3)) (h : 0 ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M)
    (X : Finset (Site n)) (Y : Finset (Site (n*3))) :
    (Apart k (X.image root) Y → MarkedDecay U X Y average (width M) 49152 t k) ∧
    (Apart k Y (X.image root) →
      MarkedDecay U Y X (fun V => (average V)ᵀ) (width M) 49152 t k) := by
  constructor
  · intro hs
    apply marked_decay ht root id _ _ _ _ (by simpa using hs)
    exact fun _ hf => (marked_average U h ht hp hf).1
  intro hs
  apply marked_decay ht id root _ _ _ _ (by simpa using hs)
  exact fun _ hf => (marked_average U h ht hp hf).2.1

theorem marked_inverse_decay (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M)
    (X Y : Finset (Site (n*3))) (hs : Apart k X Y) :
    MarkedDecay U X Y (fun V => (lifted V m)⁻¹) (width M) (6400000000000000*(1+M)) t k ∧
    MarkedDecay U X Y (fun V => (charge * lifted V m)⁻¹) (width M) (6400000000000000*(1+M)) t k := by
  constructor
  · apply marked_decay ht id id _ _ _ _ (by simpa using hs)
    exact fun _ hf => (marked_lift h hm hM ht hp hf).2
  apply marked_decay ht id id _ _ _ _ (by simpa using hs)
  exact fun _ hf => (marked_majorana h hm hM ht hp hf).2

end XuGap.Su2Construction.Weighted
end
