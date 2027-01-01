import SectorGap.StripLimits
import SectorGap.RightNodes

/-!
# Following the three limits on sparse finite grids

The order of the grid may depend on the period and all tolerances.
One subsequence gives all three readings at the moving right
endpoints. A strict margin in the deficit keeps the vacuum and
ratio tests available there.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy
namespace SectorGap.FiniteCell
open ZeroGrid EnergyGrid FromMoments BareRunning.Schedule

variable {s : BareRunning.Schedule} {L : Listing s.drive} {i : ℕ} {x H e : ℝ}

theorem interior (h : x ∈ Ioc 0 s.cost) : x ∈ Ioo s.family.lo s.family.hi := by
  refine ⟨h.1,?_⟩
  change x < 2*s.cost
  linarith [s.cost_pos,h.2]

theorem moving_probes (rel : L.Relative) (h : Reached L i x H e)
    (u : ℕ → ℝ) (hu : ∀ N, u N ∈ Ioc 0 s.cost) (lim : Tendsto u atTop (𝓝 x)) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∃ r > 0,
      Tendsto (fun j => L.sizeA i (c j) (u (c j))) atTop
        (𝓝 (Real.exp (-(vol s.family i * H)))) ∧
      Tendsto (fun j => Listing.rawRatio s.family i (c j) (u (c j))) atTop (𝓝 r) ∧
      Tendsto (fun j => energy (s.family.tr (u (c j))) i (c j)) atTop (𝓝 e) := by
  obtain ⟨hx,c,hc,r,t⟩ := h
  have S := cap L rel
  have R := L.rate_iff.mp s.rate
  have mx := Ioo_subset_Icc_self hx
  obtain ⟨d,hd,D,P,b,q⟩ := extract S R i c
  have f := q.fixed S R mx
    (show 0 < (b x).re by rw [q.bare_one (unit_rate L i) mx]; exact one_pos)
  obtain ⟨ha,hp,hz⟩ := f.identify hx (EnergyGrid.cut hd t)
  have pos : 0 < (D x).re := ha.symm ▸ Real.exp_pos _
  have hcd := hc.comp hd
  have g := lim.comp hcd.tendsto_atTop
  have a₀ := moving q.ta q.da (inside L.scalar.disk mx) g
  have p₀ := moving q.tp q.dp (inside L.scalar.disk mx) g
  have inside' (j : ℕ) := interior (s := s) (hu ((c ∘ d) j))
  refine ⟨c ∘ d,hcd,_,div_pos hp pos,?_,?_,?_⟩
  · rw [ha] at a₀
    exact a₀.congr fun j => L.ordinary_real (Ioo_subset_Icc_self (inside' j)) i _
  · exact (p₀.div a₀ pos.ne').congr fun j =>
      (ratio_eq L.scalar.disk (Ioo_subset_Icc_self (inside' j)) i _).symm
  have w := q.moving_energy S R (unit_rate L i) mx g inside' pos hp
  rw [hz,mul_div_cancel_right₀ _ (mul_pos pos hp).ne'] at w
  exact w

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.interior
#print axioms SectorGap.FiniteCell.moving_probes
