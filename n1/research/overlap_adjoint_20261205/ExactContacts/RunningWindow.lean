import ExactContacts.PhysicalWindow
import ExactContacts.WindowWords

/-!
# Almost every coupling works at all periods on both original vacua
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable (F : CouplingFamily)

theorem common_geometry (x y : ℝ) (i N : ℕ) :
    (F.tr x).lattice i N = (F.tr y).lattice i N := by
  have e : ((F.tr x).lattice i N).n = ((F.tr y).lattice i N).n :=
    LatticeDag.Energy.size_common F x y i N
  suffices h : ∀ A B : Geometry, A.n = B.n → A = B from h _ _ e
  rintro ⟨i,_,_⟩ ⟨j,_,_⟩ (h : i = j)
  subst j
  rfl

def width (i N : ℕ) (u : ℝ) :=
  radius ((F.tr F.lo).size i N) ((F.tr F.lo).β i N) u

theorem selected_windows {s : ℕ → ℕ} (a : Tendsto s atTop atTop) {u : ℕ → ℝ}
    (w : ∀ᶠ j in atTop, 0 ≤ u j ∧ u j ≤ 1/2) (v : Summable fun j => (u j)^2) :
    ∀ᵐ x ∂volume.restrict F.I, ∀ (i : ℕ) (P : Bool), ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ᶠ j in atTop, Physical ((F.tr x).lattice i (s j)) P ((F.tr x).β i (s j))
        (width F i (s j) (u j)) ε := by
  obtain ⟨c,k,_,r⟩ := F.rate
  obtain ⟨_,C,_,_,M,g⟩ := physical_range
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun P => ?_
  let l := F.tr F.lo
  let f := fun (j : ℕ) (x : ℝ) => (F.tr x).β i (s j)
  have d : ∀ j, rises F.lo F.hi c (f j) :=
    fun j x b y e t => (r i (s j) x b y e t).1
  have h : ∀ᶠ j in atTop, ∀ y, 1 ≤ y → y ≤ f j F.lo →
      y * (vacuumLaw (l.lattice i (s j)) P).average y ≤ C*(l.size i (s j):ℝ)^4 := by
    filter_upwards [a.eventually (Fluctuation.trajectory_size l i M),
      a.eventually (LinkVolume.coupling_window l i)] with j m b
    intro y p q
    rw [vacuum_average]
    exact (g (l.lattice i (s j)) m y p (q.trans b) P).2
  have y := stable_ae (fun j => vacuumLaw (l.lattice i (s j)) P) F.lt.le k d
    ((a.eventually ((running l i).eventually_ge_atTop 2)).and w) v h
  filter_upwards [y] with x b
  intro ε p t
  filter_upwards [b ε p t] with j q
  rw [common_geometry F x F.lo]
  exact physical _ _ q

theorem actual_windows {u : ℕ → ℝ}
    (w : ∀ᶠ N in atTop, 0 ≤ u N ∧ u N ≤ 1/2) (j : Summable fun N => (u N)^2) :
    ∀ᵐ x ∂volume.restrict F.I, ∀ (i : ℕ) (P : Bool), ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ᶠ N in atTop, Physical ((F.tr x).lattice i N) P ((F.tr x).β i N) (width F i N (u N)) ε := by
  exact selected_windows F tendsto_id w j

theorem full_cutoffs :
    ∀ᵐ x ∂volume.restrict F.I, ∀ (i : ℕ) (P : Bool), ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ᶠ N in atTop, Physical ((F.tr x).lattice i N) P ((F.tr x).β i N)
        (width F i N (1/(N+1:ℝ))) ε := by
  refine actual_windows F ?_ inverse_summable
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
    (by norm_num : (0:ℝ) < 1/2)] with N h
  exact ⟨by positivity,h⟩

end TiltLaw

end ExactContacts.Curvature
