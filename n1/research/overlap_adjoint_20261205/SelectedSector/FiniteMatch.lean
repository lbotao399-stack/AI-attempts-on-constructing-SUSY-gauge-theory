import SelectedSector.OrderedLimits

/-! An open test can be transferred through both physical limits.
Cofinal agreement with a prescribed complex number is sharp. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f g : D → K → ℂ} {z w : ℂ}

theorem OrderedLimit.test (h : OrderedLimit p c f z) {u : ℂ → Prop}
    (hu : ∀ᶠ v in 𝓝 z, u v) : ∀ᶠ d in p, ∀ᶠ t in c d, u (f d t) := by
  obtain ⟨a,ha,ta⟩ := h
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp hu
  filter_upwards [ha,ta.eventually (ho.mem_nhds hz)] with d hd he
  exact (hd.eventually (ho.mem_nhds he)).mono fun _ ht => hs ht

def FiniteMatch (p : Filter D) (c : D → Filter K) (f : D → K → ℂ) (w : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ d in p, ∃ᶠ t in c d, ‖f d t - w‖ < ε

theorem OrderedLimit.identify (h : OrderedLimit p c f z) (e : FiniteMatch p c f w) : w = z := by
  by_contra he
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
  have ht := h.test (u:=fun x => ‖z-w‖ / 2 < ‖x-w‖)
    (((continuous_id.sub continuous_const).norm.tendsto z).eventually (lt_mem_nhds (half_lt_self a)))
  obtain ⟨d,hd,hr⟩ := ((e _ (half_pos a)).and_eventually ht).exists
  obtain ⟨t,h₁,h₂⟩ := (hd.and_eventually hr).exists
  exact (not_lt_of_ge h₂.le) h₁

theorem OrderedLimit.matches [p.NeBot] [∀ d, (c d).NeBot] (h : OrderedLimit p c f z) :
    FiniteMatch p c f z := by
  intro ε hε
  have ht := h.test (u:=fun x => ‖x-z‖ < ε)
    (((continuous_id.sub continuous_const).norm.tendsto z).eventually
      (gt_mem_nhds (by simpa only [id_eq,sub_self,norm_zero] using hε)))
  exact ht.frequently.mono fun _ hd => hd.frequently

theorem OrderedLimit.binary (h : OrderedLimit p c f z) (e : OrderedLimit p c g w)
    (a : ℂ → ℂ → ℂ) (ha : Continuous fun u : ℂ × ℂ => a u.1 u.2) :
    OrderedLimit p c (fun d t => a (f d t) (g d t)) (a z w) := by
  obtain ⟨v,hv,tv⟩ := h
  obtain ⟨u,hu,tu⟩ := e
  refine ⟨fun d => a (v d) (u d),?_,(ha.tendsto _).comp (tv.prodMk_nhds tu)⟩
  filter_upwards [hv,hu] with d hd he
  exact (ha.tendsto _).comp (hd.prodMk_nhds he)

#print axioms XuGap.SelectedSector.OrderedLimit.test
#print axioms XuGap.SelectedSector.FiniteMatch
#print axioms XuGap.SelectedSector.OrderedLimit.identify
#print axioms XuGap.SelectedSector.OrderedLimit.matches
#print axioms XuGap.SelectedSector.OrderedLimit.binary
end XuGap.SelectedSector
