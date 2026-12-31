import SectorGap.StripLimits

/-!
# Displacement of the coupling and the volume cost

Every upper-half limit gives a shorter-period limit at a strictly
smaller coupling. Both points are interior. The loss in the deficit
uses the volume of the preceding box.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
open ZeroGrid EnergyGrid FromMoments

variable {s : Schedule} (L : Listing s.drive)

theorem descend (cnt : L.Count) (rel : L.Relative) :
    ∃ B, Bands.Transport (Reached L) s.cost (slope*Real.log 3/2) B := by
  obtain ⟨B,hB⟩ := cost_transfer L cnt rel
  refine ⟨B,?_⟩
  intro i x H e hx m
  obtain ⟨loc,c,hc,r,h⟩ := hx
  let u (j : ℕ) := x - s.offset (c j)
  have int (j : ℕ) : u j ∈ Icc (x-s.cost) (x-slope*Real.log 3/2) :=
    ⟨sub_le_sub_left (s.offset_bounds (c j)).2 _,sub_le_sub_left (s.offset_bounds (c j)).1 _⟩
  have sub : Icc (x-s.cost) (x-slope*Real.log 3/2) ⊆ Ioo s.family.lo s.family.hi := by
    intro y hy
    exact ⟨by change 0 < y; linarith [hy.1],by linarith [hy.2,increment,loc.2]⟩
  obtain ⟨y,hy,d,hd,t⟩ := isCompact_Icc.tendsto_subseq int
  have real := Ioo_subset_Icc_self loc
  let w (j : ℕ) := L.sizeA (i+1) (c j) x
  have tw : Tendsto w atTop (𝓝 (Real.exp (-(vol s.family i * (81*H))))) := by
    have a : Tendsto w atTop (𝓝 (Real.exp (-(vol s.family (i+1) * H)))) :=
      h.vacuum.congr (fun j => (Calibrated.vacuum L (i+1) real _).symm)
    rw [s.vol_next,show 81 * vol s.family i * H = vol s.family i * (81 * H) by ring] at a
    exact a
  have rat : Tendsto (fun j => Listing.rawRatio s.family i (c j+1) (u j)) atTop (𝓝 r) :=
    h.ratio.congr (fun j => (s.raw i (c j) real m.le).1.symm)
  have en : Tendsto (fun j => energy (s.family.tr (u j)) i (c j+1)) atTop (𝓝 (81*e)) :=
    (h.energy.const_mul _).congr (fun j => (s.raw i (c j) real m.le).2.symm)
  have fine : StrictMono (fun j => c (d j)+1) :=
    fun a b l => Nat.succ_lt_succ (hc (hd l))
  obtain ⟨H',g,v⟩ := capture L (H := 81*H) (B := B) (i := i)
    rel (sub hy) t (fun j => sub (int (d j))) fine h.pos (w ∘ d)
    (tw.comp hd.tendsto_atTop) (fun j => hB i _ x real m.le)
    (rat.comp hd.tendsto_atTop) (en.comp hd.tendsto_atTop)
  exact ⟨y,H',hy.2,g,v⟩

theorem first_energy (rel : L.Relative) (l : L.Small 1) (w : TwistBound L.scalar.disk) :
    ∃ K : ℝ, ∀ x H e, Reached L 0 x H e → |e| ≤ K := by
  have rate := L.rate_iff.mp s.rate
  have sm (x : ℝ) (hx : x ∈ s.family.I) :
      ∃ a₀ > 0, ∀ᶠ N in atTop, a₀ ≤ p L.scalar.disk 0 N x := by
    obtain ⟨b,hb,u⟩ := l 0 one_pos x hx
    refine ⟨b,hb,?_⟩
    filter_upwards [u] with N t
    rw [L.magnetic_real hx]
    exact t
  obtain ⟨K,h⟩ := first_bound (cap L rel) rate (unit_rate L 0) w sm
  refine ⟨K,fun x H e u => ?_⟩
  obtain ⟨hx,c,hc,r,t⟩ := u
  exact le_of_tendsto t.energy.abs
    ((hc.tendsto_atTop.eventually h).mono fun j a => a _ hx)

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.descend
#print axioms SectorGap.BareRunning.Schedule.first_energy
