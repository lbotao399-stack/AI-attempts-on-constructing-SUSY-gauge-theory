import SectorGap.WindowUniform

/-!
# The two rational readings characterize the strip sign

At a fixed period and positive ratio floor, the limiting sign even
gives upper control of short right slopes at every eligible point
of any compact interval in the strip. Conversely a single chord
somewhere in each window is enough.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.RatioTest
open ZeroGrid FromMoments BareRunning BareRunning.Schedule

variable {s : Schedule} {L : Listing s.drive} {i N : ℕ} {a b K γ ε x : ℝ}

theorem right_slope (hx : 0 < x) (hr : 0 < Listing.rawRatio s.family i N x)
    (he : -energy (s.family.tr x) i N < ε) :
    ∃ d > x, ∀ y ∈ Ioo x d,
      reading s.family i N y - reading s.family i N x ≤ ε*(y-x) := by
  have t := (hasDerivAt_iff_tendsto_slope.mp (derivative hx hr)).mono_left
    (nhdsGT_le_nhdsNE x)
  obtain ⟨d,p,z⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (t (Iio_mem_nhds he))
  refine ⟨d,p,fun y hy => ?_⟩
  have m : slope (reading s.family i N) x y < ε := z hy
  rw [slope_def_field] at m
  exact (div_le_iff₀ (sub_pos.mpr hy.1)).mp m.le

theorem pair_of_station (ha : 0 < a) (hab : a < b) (hg : 0 < γ) (he : 0 < ε)
    (h : ∀ y ∈ Icc a b, Station L i N K γ (ε/2) y) :
    Pair L (fun _ _ _ _ => False) i N K γ ε a b := by
  obtain ⟨u,l,r⟩ := exists_rat_btwn hab
  by_cases good : Real.exp (-(vol s.family i*K)) ≤ L.sizeA i N u ∧
      γ ≤ Listing.rawRatio s.family i N u
  · have t := h u ⟨l.le,r.le⟩ good.1 good.2
    obtain ⟨d,p,k⟩ := right_slope (ha.trans l) (hg.trans_le good.2) (t.trans_lt (half_lt_self he))
    obtain ⟨v,g,j⟩ := exists_rat_btwn (lt_min p r)
    exact ⟨u,v,l,g,(lt_min_iff.mp j).2,fun _ _ =>
      Or.inl (k v ⟨g,(lt_min_iff.mp j).1⟩)⟩
  obtain ⟨v,g,j⟩ := exists_rat_btwn r
  exact ⟨u,v,l,g,j,fun c z => (good ⟨c,z⟩).elim⟩

theorem endpoints_of_sign (rel : L.Relative) (sgn : Bands.Sign (Reached L) s.cost) :
    Endpoints L := by
  intro K _ ε he
  filter_upwards [sgn K _ (half_pos (half_pos he))] with i q
  intro γ hg a b ha hab hb
  filter_upwards [uniform rel (half_pos he) hg ha hb.le q] with N u
  exact pair_of_station ha hab hg he u

theorem endpoints_iff (rel : L.Relative) :
    Endpoints L ↔ Bands.Sign (Reached L) s.cost :=
  ⟨fun h => h.sign rel,endpoints_of_sign rel⟩

theorem mixed_iff (rel : L.Relative) : Mixed L ↔ Endpoints L :=
  ⟨fun h => endpoints_of_sign rel (h.sign rel),Endpoints.mixed⟩

end SectorGap.RatioTest

#print axioms SectorGap.RatioTest.right_slope
#print axioms SectorGap.RatioTest.pair_of_station
#print axioms SectorGap.RatioTest.endpoints_of_sign
#print axioms SectorGap.RatioTest.endpoints_iff
#print axioms SectorGap.RatioTest.mixed_iff
