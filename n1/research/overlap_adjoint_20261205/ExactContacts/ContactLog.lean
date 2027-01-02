import ExactContacts.VisibleLog
import ExactContacts.ContactClass
import ExactContacts.StripeRange
import ExactContacts.PhysicalThin

/-!
# All bounded-weight counterterms on the actual vacuum and sparse paths
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

theorem defect_family (hn : 4 ≤ n) (he : Even n) (ha : 0 < a) (b : 1 ≤ β)
    (x : Site n) {P : Site n → Raw} (p : ∀ j, P j ∈ rawDim d) (z : Site n → ℂ) :
    localFamily (max 14 d) (max 14 d / 2 + 2) β (a ^ (-7:ℝ)/(8*(β+1))) x
      (fun j => defect a x (P j) (z j)) := by
  intro j
  obtain ⟨e,t⟩ := defect_control hn ha x (z j) (p j)
  refine ⟨defect_continuous hn ha _ _ _,e,t,?_⟩
  have v := defect_visible hn he ha (Real.one_le_sqrt.mpr (by linarith : 1 ≤ β+1)) x (P j) (z j)
  rwa [Real.sq_sqrt (by linarith)] at v

theorem contact_log (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ a : ℝ, 0 < a →
    ∀ (x : Site b.n) (P : Raw), P ∈ rawDim d → ∀ z : ℂ,
      logarithmic b β (a ^ (-7:ℝ)/(8*(β+1))) C (defect a x P z) := by
  obtain ⟨C,c,M,t⟩ := visible_log (max 14 d) (max 14 d / 2 + 2)
  refine ⟨C,c,max 4 M,?_⟩
  intro b j β u k a y x P g z
  obtain ⟨f,e,q,w⟩ := defect_family (by omega) b.even y u x
    (P:=fun _ => P) (fun _ => g) (fun _ => z) x
  exact t b (by omega) β u k _ (by positivity) x f e q w

theorem contact_disk (d : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (tr : Trajectory) (i : ℕ) (a : ℕ → ℝ), (∀ N, 0 < a N) →
    ∀ (P : ∀ N, List (Slot (tr.size i N)) → Site (tr.size i N) → Raw)
      (z : ∀ N, List (Slot (tr.size i N)) → Site (tr.size i N) → ℂ),
      (∀ N w j, P N w j ∈ rawDim d) →
      (SeaDisk.Exclusion tr i ↔ retained tr i (fun N w => thin false
        (fun j => defect (a N) 0 (P N w j) (z N w j)) ((a N) ^ (-7:ℝ)/(8*(tr.β i N+1))) L)) := by
  obtain ⟨L,l,v,_⟩ := simultaneous (max 14 d) (max 14 d / 2 + 2)
  refine ⟨L,l,?_⟩
  intro tr i a y P z g
  apply local_disk _ _ v
  filter_upwards [trajectory_size tr i 4,(Curvature.running tr i).eventually_ge_atTop 1] with N t b
  intro w
  have h := y N
  exact ⟨by positivity,0,defect_family t (tr.lattice i N).even h b 0 (g N w) _⟩

end ExactContacts.Fluctuation
