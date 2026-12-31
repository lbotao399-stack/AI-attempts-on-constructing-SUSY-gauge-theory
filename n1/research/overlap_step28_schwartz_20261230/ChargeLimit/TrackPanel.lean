import ChargeLimit.TrackBack
import ChargeLimit.ChamberMaps

/-! A countably generated filter on which all joint tests are
pointwise bounded admits an eventual common jet bound on each
compact panel. The Baire argument takes place before picking a
sequence and allows the threshold to depend on the panel. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Coordinates
variable {p q : (ℕ → Stage) → Prop}

open Paper Ordered
variable {k n : ℕ}

theorem panel_bound {X : Type} {l : Filter X} [l.IsCountablyGenerated]
    (Q : X → LocalMap k n)
    (h : ∀ f, ∃ C : ℝ, ∀ᶠ x in l, ‖Q x f‖ ≤ C) :
    ∃ (J : Jets) (M : ℕ), ∀ᶠ x in l, ∀ f, ‖Q x f‖ ≤ bill J M f := by
  obtain ⟨s,hs⟩ := l.exists_antitone_basis
  let U (p : ℕ × ℕ) := ⋂ x ∈ s p.1, {f | ‖Q x f‖ ≤ (p.2:ℝ)}
  have hc (p) : IsClosed (U p) :=
    isClosed_biInter fun x _ => isClosed_le (Q x).continuous.norm continuous_const
  have he : ⋃ p, U p = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨C,hC⟩ := h f
    obtain ⟨m,hm⟩ := exists_nat_ge C
    obtain ⟨i,hi⟩ := hs.mem_iff.mp hC
    exact mem_iUnion.mpr ⟨(i,m),mem_iInter₂.mpr fun x hx =>
      (show ‖Q x f‖ ≤ C from hi hx).trans hm⟩
  letI := local_baire k n
  obtain ⟨p,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hc he
  have hb (g : localTests k n) : ∃ C, ∀ x : ↥(s p.1), ‖Q x.val g‖ ≤ C := by
    have h0 : Tendsto (fun c : ℂ => c • g + f) (𝓝[≠] 0) (𝓝 f) := by
      have h1 : Continuous (fun c : ℂ => c • g + f) := by fun_prop
      simpa using (h1.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    obtain ⟨c,hc,hn⟩ := ((h0.eventually (mem_interior_iff_mem_nhds.mp hf)).and
      eventually_mem_nhdsWithin).exists
    have hn' : c ≠ 0 := hn
    refine ⟨((p.2:ℝ)+p.2) / ‖c‖,fun x => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.mpr hn'),mul_comm,← norm_smul,← map_smul]
    have ha : ‖Q x.val (c • g + f)‖ ≤ (p.2:ℝ) := mem_iInter₂.mp hc _ x.property
    have hh : ‖Q x.val f‖ ≤ (p.2:ℝ) := mem_iInter₂.mp (interior_subset hf) _ x.property
    have ht := (norm_sub_le _ _).trans (add_le_add ha hh)
    rwa [← map_sub,add_sub_cancel_right] at ht
  have ht : Costs (fun (x : ↥(s p.1)) g => ‖Q x.val g‖) := {
    closed := fun x _ => isClosed_le (Q x.val).continuous.norm continuous_const
    sub := fun _ _ _ => by rw [map_sub]; exact norm_sub_le _ _
    scale := fun _ _ _ => by rw [map_smul,norm_smul] }
  obtain ⟨J,M,hJ⟩ := ht.bound hb
  exact ⟨J,M,hs.mem_iff.mpr ⟨p.1,fun x hx g => hJ g ⟨x,hx⟩⟩⟩

theorem tracked_bound {X : Type} {l : Filter X} [l.IsCountablyGenerated]
    (Q : X → ℂ) (h : ∀ σ : ℕ → X, Tendsto σ atTop l → ∃ C : ℝ, ∀ n, ‖Q (σ n)‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ x in l, ‖Q x‖ ≤ C := by
  obtain ⟨s,hs⟩ := l.exists_antitone_basis
  by_contra hn
  have hu (n : ℕ) : ∃ x ∈ s n, (n:ℝ) < ‖Q x‖ := by
    by_contra! hp
    exact hn ⟨n,hs.mem_iff.mpr ⟨n,fun x hx => hp x hx⟩⟩
  choose σ hσ ht using hu
  obtain ⟨C,hC⟩ := h σ (hs.tendsto hσ)
  obtain ⟨n,hn⟩ := exists_nat_ge C
  exact (ht n).not_ge ((hC n).trans hn)

end ChargeLimit.Coordinates
