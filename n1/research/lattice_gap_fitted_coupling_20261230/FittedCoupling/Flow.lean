import FittedCoupling.Boxes

/-!
# Fine-to-coarse induction without a common polydisk assumption

Start at the last slot. For the correction at j stop at the input of
step j, so no restriction on a coordinate at or below j is used.
-/

noncomputable section

open Set
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitReality948
open XuGap.ActualU03CauchyLine948 XuGap.ActualU03Ray948

namespace FittedCoupling

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] {c : Trial n} {r : Fin (n+1) → ℝ} {d : ℕ → ℝ}

def incoming (a : Trial n → Fin (n+1) → E) (j : Fin n) (b : Trial n) : ℂ × E :=
  (b j.succ, a b j.succ)

/-- The two projections must be read on the very same input. Equations
are requested only where that individual reset is admissible. -/
structure Follows (S : Schedule E c r d) (a : Trial n → Fin (n+1) → E)
    (Δ : Trial n → ℕ → ℂ) : Prop where
  top : ∀ b, b (Fin.last n) ∈ slot c r (Fin.last n) →
    a b (Fin.last n) = S.start.labels.value (b (Fin.last n))
  edge : ∀ (j : Fin n) b, incoming a j b ∈ input c r S.room j →
    a b j.castSucc = (S.update j).labels.value (incoming a j b) ∧
    Δ b j.val = (S.read j).delta (incoming a j b)

variable [CompleteSpace E] [NormedStarGroup E]
  {S : Schedule E c r d} {a : Trial n → Fin (n+1) → E} {Δ : Trial n → ℕ → ℂ}
  {U : Set ℂ} {v : ℂ → Trial n}

/-- Start at n and use only the slots from s through n. This includes
the coarsest output s = 0, also at depth zero. -/
theorem state_tracks (h : Follows S a Δ) (ho : IsOpen U) (s : Fin (n+1))
    (slots : ∀ t : Fin (n+1), s.val ≤ t.val →
      Tracks U (slot c r t) (fun z => v z t) (fun z => conjugate (v z) t)) :
    Tracks U (S.room s).domain (fun z => a (v z) s) (fun z => a (conjugate (v z)) s) := by
  induction s using Fin.reverseInduction with
  | last =>
    have b := slots (Fin.last n) le_rfl
    apply tracks_replace (entry_tracks S.start ho b)
    · exact fun _ hz => h.top _ (b.maps hz)
    · intro z hz
      apply h.top
      exact slot_reflect S.real r _ (b.maps hz)
  | cast i ih =>
    have hi : i.castSucc.val ≤ i.succ.val := Nat.le_succ _
    have k := tracks_pair (slots i.succ hi) (ih (fun t ht => slots t (hi.trans ht)))
    apply tracks_replace (entry_tracks (S.update i) ho k)
    · exact fun _ hz => (h.edge i _ (k.maps hz)).1
    · intro z hz
      have hr := input_reflect S.real r S.room i (k.maps hz)
      rw [← k.reflected z hz] at hr
      exact (h.edge i _ hr).1

theorem input_tracks (h : Follows S a Δ) (j : Fin n) (p : TailPath j.val c r U v) :
    Tracks U (input c r S.room j) (fun z => incoming a j (v z))
      (fun z => incoming a j (conjugate (v z))) :=
  tracks_pair (coordinate_tracks p j.succ (Nat.lt_succ_self _))
    (state_tracks h p.opened j.succ
      (fun s hs => coordinate_tracks p s ((Nat.lt_succ_self j.val).trans_le hs)))

/-- All three consequences hold simultaneously along any admissible
curve in the finer tail, with the local price at j unchanged. -/
theorem delta_tracks (h : Follows S a Δ) (j : Fin n) (p : TailPath j.val c r U v) :
    Tracks U {z : ℂ | ‖z‖ ≤ d j.val} (fun z => Δ (v z) j.val)
      (fun z => Δ (conjugate (v z)) j.val) := by
  have k := input_tracks h j p
  apply tracks_replace (reading_tracks (S.read j) p.opened k (S.budget j))
  · exact fun _ hz => (h.edge j _ (k.maps hz)).2
  · intro z hz
    have hr := input_reflect S.real r S.room j (k.maps hz)
    rw [← k.reflected z hz] at hr
    exact (h.edge j _ hr).2

theorem delta_point (h : Follows S a Δ) (j : Fin n) {b : Trial n}
    (hb : b ∈ tailBox j.val c r) :
    ‖Δ b j.val‖ ≤ d j.val ∧ Δ (conjugate b) j.val = star (Δ b j.val) := by
  have p : TailPath j.val c r univ (fun _ => b) :=
    ⟨isOpen_univ, fun _ _ => hb, fun s _ => differentiableOn_const (b s)⟩
  have k := delta_tracks h j p
  exact ⟨k.maps (mem_univ 0), k.reflected 0 (mem_univ 0)⟩

theorem delta_line (h : Follows S a Δ) (j : Fin n) (b b' : Trial n) :
    DifferentiableOn ℂ (fun z => Δ (ray b b' z) j.val)
      {z | ray b b' z ∈ tailBox j.val c r} :=
  (delta_tracks h j (ray_path j.val c r b b')).hol

/-- The entire state on a holomorphic family of box-valued trials.
This conclusion controls the arrays themselves, beyond the scalar reads. -/
theorem box_states (h : Follows S a Δ) (hr : ∀ s, 0 < r s)
    (ho : IsOpen U) (hd : DifferentiableOn ℂ v U)
    (hm : MapsTo v U (box c r)) (s : Fin (n+1)) :
    Tracks U (S.room s).domain (fun z => a (v z) s) (fun z => a (conjugate (v z)) s) := by
  apply state_tracks h ho
  intro t _
  refine ⟨?_, differentiableOn_pi.mp hd t, fun _ _ => rfl⟩
  intro z hz
  exact (hm hz t).trans_lt (by linarith [hr t])

end FittedCoupling

#print axioms FittedCoupling.state_tracks
#print axioms FittedCoupling.input_tracks
#print axioms FittedCoupling.delta_tracks
#print axioms FittedCoupling.delta_point
#print axioms FittedCoupling.delta_line
#print axioms FittedCoupling.box_states
