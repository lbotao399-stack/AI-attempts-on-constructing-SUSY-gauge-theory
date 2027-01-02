import ExactContacts.TreeEdge

/-!
# Exact product law on every directed forest under every invariant integrable density
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (d : Site n → Fin 4) (E : Site n → Set SU2) (V : Finset (Site n))

def forestSet : Set (Config n) := {A | ∀ x ∈ V, A (x,d x) ∈ E x}

omit [NeZero n] in
theorem forest_measurable (m : ∀ x, MeasurableSet (E x)) : MeasurableSet (forestSet d E V) := by
  have e : forestSet d E V = ⋂ x ∈ V, onLink x (d x) (E x) := by
    ext A
    simp [forestSet,onLink]
  rw [e]
  exact V.measurableSet_biInter (fun x _ => onLink_meas _ _ (m x))

theorem forest_free {x : Site n} (a : x ∉ V) (b : ∀ y ∈ V, advance y (d y) ≠ x)
    (u : SU2) (A : Config n) :
    gaugeMove (atSiteGauge x u) A ∈ forestSet d E V ↔ A ∈ forestSet d E V := by
  change (∀ y ∈ V, _ ∈ E y) ↔ ∀ y ∈ V, _ ∈ E y
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  rw [away_action x _ (fun h => a (h ▸ hy)) (b y hy)]

theorem invariant_forest (f : Config n → ℝ) (a : Integrable f (linkMeasure n))
    (h : ∀ g A, f (gaugeMove g A) = f A)
    (m : ∀ x, MeasurableSet (E x)) (k : Site n → ℕ)
    (b : ∀ x ∈ V, k x < k (advance x (d x))) :
    (∫ A in forestSet d E V, f A ∂linkMeasure n) =
      (∏ x ∈ V, gaugeHaar.real (E x)) * ∫ A, f A ∂linkMeasure n := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with e|v
    · simp [e,forestSet]
    obtain ⟨x,hx,l⟩ := V.exists_min_image k v
    have z : advance x (d x) ≠ x := fun u => (b x hx).ne (congrArg k u.symm)
    have v₀ : ∀ y ∈ V.erase x, advance y (d y) ≠ x := by
      intro y hy
      have t := (Finset.mem_erase.mp hy).2
      exact fun u => ((l y t).trans_lt (b y t)).ne (congrArg k u.symm)
    have w : forestSet d E V = onLink x (d x) (E x) ∩ forestSet d E (V.erase x) := by
      conv_lhs => rw [← Finset.insert_erase hx]
      ext A
      simp [forestSet,onLink]
    have p := forest_measurable d E (V.erase x) m
    have r := edge_average x (d x) z (m x) _ (a.indicator p) (fun u A => by
      classical
      simp only [Set.indicator_apply,forest_free d E _ (Finset.not_mem_erase x V) v₀ u A,h])
    rw [w,← setIntegral_indicator p,r,integral_indicator p,ih _ (Finset.erase_ssubset hx)
      (fun y hy => b y (Finset.mem_erase.mp hy).2),← mul_assoc,mul_comm (gaugeHaar.real (E x)),
      V.prod_erase_mul _ hx]

end ExactContacts.Marked
