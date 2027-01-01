import ExactContacts.Distance
import ExactContacts.LocalMass

/-! # The physical separation of a pair does not depend on its sheets -/

noncomputable section
open GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked

def interiorBand (d r : ℝ) : Set (E4 × E4) :=
  (closed (3/4*d) ×ˢ closed (3/4*d)) ∩ {z | r ≤ separation d z}

theorem band_compact (d r : ℝ) : IsCompact (interiorBand d r) :=
  ((closed_compact _).prod (closed_compact _)).inter_right
    (isClosed_le continuous_const (separation_continuous _))

theorem band_in {d r : ℝ} (p : 0 < d) (q : 0 < r) :
    interiorBand d r ⊆ interiorPairs d := by
  have h : (3:ℝ)/4*d < d := by linarith
  exact fun z t => ⟨⟨fun i => (t.1.1 i).trans_lt h,fun i => (t.1.2 i).trans_lt h⟩,
    (apart_iff p _ _).mpr (q.trans_le t.2)⟩

def radius {n : ℕ} [NeZero n] (x y : Site n) :=
  Metric.infDist (fraction x - fraction y) translations

variable {P : Programme} (X : Auxiliary P) (N : ℕ) (x y : Site (X.size N))

abbrev Sheet := Fin 4 → Bool

theorem chart_translate (s : Sheet) :
    chart X.d (X.pos N (copySite x s)) - fraction x ∈ translations := by
  refine ⟨(fun i => if s i then -1 else 0),?_⟩
  ext i
  rw [Pi.sub_apply,chart_copy]
  by_cases a : s i = true <;> simp [a]

theorem radius_eq (s t : Sheet) :
    separation X.d (locations X N (copySite x s,copySite y t)) = radius x y := by
  let u := chart X.d (X.pos N (copySite x s))
  let v := chart X.d (X.pos N (copySite y t))
  have w : (u - fraction x) - (v - fraction y) ∈ translations := by
    obtain ⟨k,e⟩ := chart_translate X N x s
    obtain ⟨l,q⟩ := chart_translate X N y t
    refine ⟨k-l,?_⟩
    unfold u v
    rw [← e,← q]
    ext i
    simp
  change Metric.infDist (u-v) translations = _
  rw [show u-v = (fraction x - fraction y) + ((u - fraction x) - (v - fraction y)) by abel,
    periodic_dist _ _ w]
  rfl

theorem middle_sheet :
    ∃ s : Sheet, X.pos N (copySite x s) ∈ closed (3/4*X.d) := by
  obtain ⟨s,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sheet_sum X N x).trans_ne one_ne_zero)
  exact ⟨s,sheet_support X.d_pos (subset_tsupport _ h)⟩

theorem central_pair {r : ℝ} (a : r ≤ radius x y) :
    ∃ s t : Sheet, locations X N (copySite x s,copySite y t) ∈ interiorBand X.d r := by
  obtain ⟨s,p⟩ := middle_sheet X N x
  obtain ⟨t,q⟩ := middle_sheet X N y
  exact ⟨s,t,⟨p,q⟩,a.trans_eq (radius_eq X N x y s t).symm⟩

end ExactContacts.Marked
