import StressSamples.PathTest

/-! An unknown set of corruptions can be applied to the actual finite readings before reconstruction. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
theorem compose_precise {k : ℕ} {p : Schedule} {a b c : ℕ → ℂ}
    (h : Stable k p a b) (l : Precise k b c) : Stable k p a c := by
  intro δ hd M
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((precise_iff _ _).mp l _ (half_pos hd))
  filter_upwards [h _ (half_pos hd) (max M N)] with n hn
  obtain ⟨G,hg,good⟩ := hn
  refine ⟨G,hg,fun i hi => ?_⟩
  obtain ⟨hlo,h1⟩ := good i hi
  have h2 := hN _ (le_of_max_le_right hlo)
  refine ⟨le_of_max_le_left hlo,(dist_triangle _ (b (p.query n i)) _).trans ?_⟩
  exact (add_le_add h1 h2).trans (by rw [← add_mul,add_halves])

def Admissible (S : Sampling T) (p : Places S → Schedule) (a b : Places S → ℕ → ℂ) : Prop :=
  ∀ t, 0 < (pair S t.1).length → Stable (pair S t.1).length (p t) (a t) (b t)

theorem self_admissible (S : Sampling T) (b : Places S → ℕ → ℂ) :
    Admissible S (fun _ => single) b b :=
  fun _ _ => (single_iff _ _).mpr (precise_self _ _)

theorem sound_of_admissible {S : Sampling T} {r : T.L → Label} {A : Schwinger}
    {e : Places S ↪ ℕ} {p : Places S → Schedule} {a b : Places S → ℕ → ℂ}
    (h : Admissible S p a b) (w : Within S r A e b) : Sound S r A p a :=
  fun t ht => compose_precise (h t ht) (within_precise w t)

def AllReports (S : Sampling T) (j : Slot S ↪ ℕ) (b : Places S → ℕ → ℂ) : Prop :=
  ∀ p a, Admissible S p a b → Tendsto (output S j p a) atTop (𝓝 0)

def OneReport (S : Sampling T) (j : Slot S ↪ ℕ) (b : Places S → ℕ → ℂ) : Prop :=
  ∃ p a, Admissible S p a b ∧ Tendsto (output S j p a) atTop (𝓝 0)

theorem all_one {S : Sampling T} {j : Slot S ↪ ℕ} {b : Places S → ℕ → ℂ}
    (h : AllReports S j b) : OneReport S j b :=
  ⟨_,_,self_admissible S b,h _ _ (self_admissible S b)⟩

variable {P : Programme}

theorem all_of_charge (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ) (h : StressCharge (P.limit s).T) :
    EventuallyEvery (fun i N => AllReports S j (menu P s S r e i N)) := by
  obtain ⟨b,hb⟩ := menu_floor s S r e
  refine ⟨b,fun i N htail p a ha => ?_⟩
  rw [output_eq tie s (sound_of_admissible ha (hb i N htail)) j]
  exact (observed_iff tie s hf S hr j).mpr h

theorem cofinal_one_of_all {s : Selection P.R} {S : Sampling (P.limit s).T}
    {r : (P.limit s).T.L → Label} {e : Places S ↪ ℕ} {j : Slot S ↪ ℕ}
    (h : EventuallyEvery (fun i N => AllReports S j (menu P s S r e i N))) :
    ArbitrarilyLate (fun i N => OneReport S j (menu P s S r e i N)) := by
  obtain ⟨b,hb⟩ := h
  exact eventually_late ⟨b,fun i N ht => all_one (hb i N ht)⟩

theorem charge_of_one (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) (S : Sampling (P.limit s).T)
    {r : (P.limit s).T.L → Label} (hr : Function.RightInverse r (P.limit s).read)
    (e : Places S ↪ ℕ) (j : Slot S ↪ ℕ)
    (h : ArbitrarilyLate (fun i N => OneReport S j (menu P s S r e i N))) :
    StressCharge (P.limit s).T := by
  obtain ⟨b,hb⟩ := menu_floor s S r e
  obtain ⟨i,N,_,_,hpath,p,a,ha,hz⟩ := h b
  rw [output_eq tie s (sound_of_admissible ha (hb i N hpath)) j] at hz
  exact (observed_iff tie s hf S hr j).mp hz

#print axioms StressSamples.compose_precise
#print axioms StressSamples.Admissible
#print axioms StressSamples.self_admissible
#print axioms StressSamples.sound_of_admissible
#print axioms StressSamples.AllReports
#print axioms StressSamples.OneReport
#print axioms StressSamples.all_one
#print axioms StressSamples.all_of_charge
#print axioms StressSamples.cofinal_one_of_all
#print axioms StressSamples.charge_of_one

end StressSamples
