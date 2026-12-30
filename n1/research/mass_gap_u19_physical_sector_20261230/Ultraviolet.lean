import PhysicalSector.Grid
import PhysicalSector.Selection
import LatticeGap.Nodes

/-! From ordinary mixed four-point asymptotics to one fixed profile and
a positive lower bound for all sufficiently large periods, then cutoffs. -/

noncomputable section
open Filter GoT LatticeGap
open scoped Topology
namespace PhysicalSector

variable {tr : Trajectory} {R : Renormalization tr} {S : Schwinger}

/-- A test on ordinary mixed Schwinger values. The fields can depend on the
short-distance scale q. The same four fields and profiles are used for all
128 translates. First take q to infinity at fixed profile index n. -/
def MixedWick (S : Schwinger) : Prop :=
  ∃ (V : ℕ → Fin 4 → Label) (f : ℕ → ℕ → Fin 4 → Test) (a : ℕ → E4)
    (G : ℕ → (Fin 4 → ℤ) → ℂ),
    (∀ q j, V q j ∈ Label.dim 6) ∧ (∀ n q, TimeOrdered (f n q)) ∧
    (∀ q, a q 0 = 0) ∧ ∀ y ∈ sites grid 0,
      (∀ n, Tendsto (fun q => S 4 (V q) (moved (f n q) (offset (a q) y)))
        atTop (𝓝 (G n y))) ∧
      Tendsto (fun n => G n y) atTop (𝓝 ((wick y : ℂ) / (Real.pi : ℂ)^8))

theorem fixed_test (h : MixedWick S) :
    ∃ (V : Fin 4 → Label) (f : Fin 4 → Test) (a : E4),
      (∀ j, V j ∈ Label.dim 6) ∧ TimeOrdered f ∧ a 0 = 0 ∧
      differences (shifts fun _ => a) (fun y => S 4 V (moved f y)) 0 ≠ 0 := by
  obtain ⟨V, f, a, G, hV, hf, ha, lim⟩ := h
  have h₁ := cube_limit (l := grid) (y := 0) (f := G)
    (g := fun y => (wick y : ℂ) / (Real.pi : ℂ)^8) (fun y hy => (lim y hy).2)
  obtain ⟨n, hn⟩ := (h₁.eventually_ne wick_ne).exists
  have h₂ := cube_limit (l := grid) (y := 0)
    (f := fun q y => S 4 (V q) (moved (f n q) (offset (a q) y)))
    (g := G n) (fun y hy => (lim y hy).1 n)
  obtain ⟨q, hq⟩ := (h₂.eventually_ne hn).exists
  refine ⟨V q, f n q, a q, hV q, hf n q, ha q, ?_⟩
  rw [← cube_grid]
  exact hq

theorem finite_floor (hs : LimitIs R S) (h : MixedWick S) : FourPoint R := by
  obtain ⟨V, f, a, hV, hf, ha, ne⟩ := fixed_test h
  obtain ⟨box, lim⟩ := hs
  let u : Fin 7 → E4 := fun _ => a
  let g (B : Schwinger) := differences (shifts u) (fun y => B 4 V (moved f y)) 0
  have sp := shifts_spatial (x := u) (fun _ => ha)
  have z : spatial 0 := fun _ => rfl
  have l (t) (ht : spatial t) := lim 4 V (moved f t) (moved_ordered hf ht)
  have inner : ∀ᶠ i in atTop, Tendsto (fun N => measured R i N V f u) atTop (𝓝 (g (box i))) :=
    differences_box (f := fun i N y => R.corr i N V (moved f y))
      (g := fun i y => box i 4 V (moved f y)) sp z (fun t ht => (l t ht).1)
  have outer : Tendsto (fun i => g (box i)) atTop (𝓝 (g S)) :=
    differences_limit (f := fun i y => box i 4 V (moved f y))
      (g := fun y => S 4 V (moved f y)) sp z (fun t ht => (l t ht).2)
  have pos : 0 < ‖g S‖ := norm_pos_iff.mpr ne
  refine ⟨V, f, u, ‖g S‖ / 2, hV, hf, fun _ => ha, half_pos pos, ?_⟩
  filter_upwards [inner, outer.norm.eventually (lt_mem_nhds (half_lt_self pos))] with i hi h
  exact (hi.norm.eventually (lt_mem_nhds h)).mono fun _ e => e.le

#print axioms PhysicalSector.MixedWick
#print axioms PhysicalSector.fixed_test
#print axioms PhysicalSector.finite_floor
end PhysicalSector
