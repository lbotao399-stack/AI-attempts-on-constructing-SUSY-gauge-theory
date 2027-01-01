import PressureWindow.Patch

/-! Choose a subgrid beyond any two prescribed index bounds. The limiting trajectory and mass conditions on this grid are the original ones. No new mass is required on the complement. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace PressureWindow

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy SelectedVacua
variable {t v : Trajectory} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}

def Agrees (t v : Trajectory) (p c : ℕ → ℕ) : Prop :=
  ∀ i N, ¬(i ∈ range p ∧ N ∈ range c) → v.m i N = t.m i N

theorem extend_grid (e : massless v = massless (t.sub p c hp hc)) :
    ∃ y, massless y = massless t ∧ Agrees t y p c ∧ y.sub p c hp hc = v := by
  let y : Trajectory := {t with
    m := patch t v p c
    m_nonneg := patch_nn hp hc t v, m_lim := patch_lim e}
  refine ⟨y,rfl,fun _ _ h => patch_off hp t v h,?_⟩
  have ext {a b : Trajectory} (z : massless a = massless b) (m : a.m = b.m) : a = b := by
    cases a
    cases b
    cases z
    cases m
    rfl
  exact ext e.symm (funext fun i => funext fun N => patch_at hp hc t v i N)

def Far (b : ℕ → ℕ) (p c : ℕ → ℕ) : Prop :=
  ∀ i, b i ≤ p i ∧ b i ≤ c i

theorem farther (b : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) :
    ∃ q, StrictMono q ∧ Far b (p ∘ q) (c ∘ q) := by
  let q : ℕ → ℕ := Nat.rec (b 0) fun n z => max (b (n+1)) (z+1)
  have w : StrictMono q := strictMono_nat_of_lt_succ (fun i =>
    (Nat.lt_succ_self (q i)).trans_le (le_max_right _ _))
  have g (i : ℕ) : b i ≤ q i := by
    cases i with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  exact ⟨q,w,fun i => ⟨(g i).trans (hp.id_le _),(g i).trans (hc.id_le _)⟩⟩

def Realizes (t v : Trajectory) (b : ℕ → ℕ) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Far b p c ∧ Agrees t v p c ∧
    ∃ (R : Renormalization (v.sub p c hp hc)) (w : Vacua) (ξ : ℂ), Constructed R w ξ

end PressureWindow

#print axioms PressureWindow.extend_grid
#print axioms PressureWindow.farther
