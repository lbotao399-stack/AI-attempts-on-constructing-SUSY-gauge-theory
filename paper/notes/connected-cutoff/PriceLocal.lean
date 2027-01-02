import PriceFrozen

/-! # Locality of the charge without additional flag queries -/

set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical Matrix.Norms.Frobenius

variable {G : Gauge} {n : Side} {D : Clip} {a : BudgetPoint}

theorem price_flag_subset (ha : 2 ≤ a.B) (X : Support n) (U V : Config G n)
    (he : Agrees (region a X) U V) :
    X ⊆ flags a.threshold U ↔ X ⊆ flags a.threshold V := by
  have hf := flags_agree a.threshold U V X
    (agrees_mono he (fun _ hx => price_inspected_subset ha X hx))
  simp only [← Finset.inter_eq_left, hf]

/-- The skin lies within two steps of the native site. A face incident
to the skin adds at most two steps to its base and two to a corner. -/
theorem price_skin_inspected {B : ℕ} (hB : 6 ≤ B) (i : Key n) :
    inspected i.skin ⊆ halo B {i.native} := by
  intro y hy
  refine halo_spec.mpr ⟨i.native, Finset.mem_singleton_self _, ?_⟩
  rcases Finset.mem_union.mp hy with hy | hy
  · exact (i.nearby hy).trans (by omega)
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hy
  by_cases h : Disjoint i.skin (touched p)
  · simp [h] at hp
  rw [if_neg h] at hp
  obtain ⟨x, hx, hxp⟩ := Finset.not_disjoint_iff.mp h
  have hx' := i.nearby hx
  have h1 := visit_near p hxp
  have h2 := visit_near p hp
  rw [separation_comm y p.1] at h2
  have h3 := separation_triangle x p.1 y
  have h4 := separation_triangle i.native x y
  omega

theorem price_owed_local (hD : Decent D a) (ha : 6 ≤ a.B) (i : Key n) :
    LocalOn (halo a.B {i.native}) (Key.owed D a i (G := G)) := by
  intro U V he
  have hf := flags_agree a.threshold U V i.skin
    (agrees_mono he (fun _ hx => price_skin_inspected ha i hx))
  have hhealthy : Healthy a.threshold (touched i.root) (i.frame U) ↔
      Healthy a.threshold (touched i.root) (i.frame V) := by
    rw [← i.spins_healthy U, ← i.spins_healthy V]
    simp only [Healthy, Finset.disjoint_iff_inter_eq_empty, hf]
  have hkept : PathData.kept D a.threshold i.root.1 (i.frame U) ↔
      PathData.kept D a.threshold i.root.1 (i.frame V) :=
    decide_eq_decide.mp (Key.kept_reads D a i hD U V he)
  have hface := i.readable U V he i.root (by simpa [Key.root] using hD.radius)
  have hclass (φ : G.El → ℝ) (hinv : ∀ u, φ u⁻¹ = φ u)
      (hconj : ∀ u k, φ (k * u * k⁻¹) = φ u) :
      φ (faceValue (i.frame U) i.root) = φ (faceValue (i.frame V) i.root) := by
    unfold Key.frame
    rw [Face.send_price U i.root i.1 i.native φ hinv hconj,
      Face.send_price V i.root i.1 i.native φ hinv hconj, hface]
  have hc := hclass G.chord G.chord_inv (fun u k => G.chord_conj k u)
  have hp := hclass G.price G.price_inv (fun u k => G.price_conj k u)
  have hk := hclass (fun u => ‖G.curvature u‖) (by simp)
    (by simp [Gauge.curvature_conjugate])
  simp only [Key.owed, due, hhealthy, hkept, hc, hp, hk]

theorem price_charge_local (hD : Decent D a) (ha : 6 ≤ a.B) (X : Support n) :
    LocalOn (region a X) (charge D a X (G := G)) := by
  intro U V he
  unfold charge
  refine congrArg (share * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : i.native ∈ halo a.B X
  · rw [if_pos hi, if_pos hi]
    exact price_owed_local hD ha i U V
      (agrees_mono he (fun _ hx => region_test a hi hx))
  · simp only [if_neg hi]

end Paper.Occupied
