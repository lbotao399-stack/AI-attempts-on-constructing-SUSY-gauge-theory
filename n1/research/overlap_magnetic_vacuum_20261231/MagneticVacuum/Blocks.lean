import MagneticVacuum.Rectangles

/-! The successful period inside each finite block may vary with the cutoff. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

/-- The blocks only escape to infinity. They can overlap, have unbounded cardinality
and have no a priori choice of a successful period. -/
def Blocks (F : ℕ → ℕ → Prop) : Prop :=
  ∃ W : ℕ → Finset ℕ, (∀ j, ∀ i ∈ W j, j ≤ i) ∧
    ∀ k m : ℕ, ∃ N ≥ m, ∀ j ≤ k, ∃ i ∈ W j, F i N

theorem blocks_iff (F : ℕ → ℕ → Prop) : Blocks F ↔ Rectangles F := by
  classical
  constructor
  · rintro ⟨W,esc,meet⟩
    choose n hn hit using fun k => meet k k
    let x : ℕ → ℕ → Bool := fun k i => decide (F i (n k))
    obtain ⟨v, r, hr, hlim⟩ := CompactSpace.tendsto_subseq x
    have stable (A : Finset ℕ) : ∀ᶠ k in atTop, ∀ i ∈ A, x (r k) i = v i :=
      (Filter.eventually_all_finset A).2 fun i _ =>
        (tendsto_pi_nhds.mp hlim i).eventually (show ∀ᶠ z in 𝓝 (v i), z = v i from
          (isOpen_discrete ({v i} : Set Bool)).mem_nhds rfl)
    have hw (j : ℕ) : ∃ i ≥ j, v i = true := by
      obtain ⟨k, hs, hkj⟩ := ((stable (W j)).and (eventually_ge_atTop j)).exists
      obtain ⟨i, hi, good⟩ := hit (r k) j (hkj.trans (hr.id_le k))
      exact ⟨i, esc _ _ hi, (hs i hi).symm.trans (decide_eq_true good)⟩
    choose u hu hv using hw
    let p : ℕ → ℕ := Nat.rec (u 0) (fun _ prev => u (prev+1))
    have hp : StrictMono p := strictMono_nat_of_lt_succ fun k => hu (p k+1)
    have good (j) : v (p j) = true := by
      cases j with
      | zero => exact hv 0
      | succ k => exact hv (p k+1)
    refine ⟨p, hp, fun k m => ?_⟩
    obtain ⟨a, ha, hm⟩ := ((stable ((Finset.range (k+1)).image p)).and (eventually_ge_atTop m)).exists
    refine ⟨n (r a), hm.trans ((hr.id_le a).trans (hn _)), fun j hj => ?_⟩
    have h := ha (p j) (Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    exact of_decide_eq_true (h.trans (good j))
  · rintro ⟨p, hp, meet⟩
    refine ⟨fun j => {p j}, fun j i hi => ?_, fun k m => ?_⟩
    · rw [Finset.mem_singleton.mp hi]
      exact hp.id_le _
    · obtain ⟨N, hm, h⟩ := meet k m
      exact ⟨N, hm, fun j hj => ⟨p j, Finset.mem_singleton_self _, h j hj⟩⟩

end MagneticVacuum

#print axioms MagneticVacuum.blocks_iff
