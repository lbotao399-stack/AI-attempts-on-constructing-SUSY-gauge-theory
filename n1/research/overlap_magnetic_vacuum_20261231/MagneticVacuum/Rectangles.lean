import MagneticVacuum.Signal

/-! Finite simultaneous witnesses, with the cutoff chosen after the finite list of periods. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

/-- A single list of periods. For every prefix the set of common cutoffs is unbounded. -/
def Rectangles (F : ℕ → ℕ → Prop) : Prop :=
  ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ k m : ℕ, ∃ N ≥ m, ∀ j ≤ k, F (p j) N

theorem rectangle_axes {F : ℕ → ℕ → Prop} (h : Rectangles F) :
    ∃ p c : ℕ → ℕ, StrictMono p ∧ StrictMono c ∧ ∀ i N, i ≤ N → F (p i) (c N) := by
  obtain ⟨p, hp, h⟩ := h
  choose w hw good using h
  let c : ℕ → ℕ := Nat.rec (w 0 0) (fun k prev => w (k+1) (prev+1))
  have hc : StrictMono c := strictMono_nat_of_lt_succ fun k => hw (k+1) (c k+1)
  refine ⟨p, c, hp, hc, fun i N hi => ?_⟩
  cases N with
  | zero => exact good 0 0 i hi
  | succ k => exact good (k+1) (c k+1) i hi

theorem rectangles_iff (F : ℕ → ℕ → Prop) : Rectangles F ↔
    ∃ p c : ℕ → ℕ, StrictMono p ∧ StrictMono c ∧
      ∀ᶠ i in atTop, ∀ᶠ N in atTop, F (p i) (c N) := by
  constructor
  · intro h
    obtain ⟨p,c,hp,hc,h⟩ := rectangle_axes h
    exact ⟨p,c,hp,hc,Eventually.of_forall fun i => (eventually_ge_atTop i).mono (h i)⟩
  · rintro ⟨p,c,hp,hc,h⟩
    obtain ⟨i₀, hi⟩ := eventually_atTop.1 h
    refine ⟨fun i => p (i₀ + i), fun i j hij => hp (Nat.add_lt_add_left hij i₀), fun k m => ?_⟩
    have hall := (Filter.eventually_all_finset (Finset.range (k+1))).2
      (fun j _ => hi (i₀ + j) (Nat.le_add_right _ _))
    obtain ⟨N, hN, hm⟩ := (hall.and (hc.tendsto_atTop.eventually (eventually_ge_atTop m))).exists
    exact ⟨c N, hm, fun j hj => hN j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩

theorem signal_of_rectangles {X : Auxiliary P} {b : ℝ} (hb : 0 < b)
    (h : Rectangles fun i N =>
      b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ ‖pairInt X i N‖) :
    Signal X := by
  obtain ⟨p, c, hp, hc, high⟩ := (rectangles_iff _).1 h
  exact signal_of_absolute hp hc hb high

end MagneticVacuum

#print axioms MagneticVacuum.rectangle_axes
#print axioms MagneticVacuum.rectangles_iff
#print axioms MagneticVacuum.signal_of_rectangles
