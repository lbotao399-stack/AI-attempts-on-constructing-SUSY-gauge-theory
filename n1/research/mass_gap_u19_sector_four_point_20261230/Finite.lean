import SectorFourth.Packet

/-! First remove the cutoff at fixed period. Then remove the period, for all fourteen readings together. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}
variable {M : Mixture} {tr : Trajectory} {R : Renormalization tr}

def regulated (s : Selection R) (i N : ℕ) : Schwinger :=
  fun _ v f => (R.sub s.p s.c s.hp s.hc).corr i N v f

theorem observe_limit (p : Packet M) {S : Schwinger} {A : ℕ → Schwinger}
    (h : ∀ j d, Tendsto (fun n => A n _ (select p.v j d) (select p.profiles.f j d))
      atTop (𝓝 (S _ (select p.v j d) (select p.profiles.f j d)))) :
    Tendsto (fun n => p.observe (A n)) atTop (𝓝 (p.observe S)) :=
  Filter.Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun j => h j false)
    (tendsto_pi_nhds.mpr fun j => (Complex.continuous_re.tendsto _).comp (h j true))

theorem two_limits (s : Selection R) (p : Packet M) :
    ∃ x : ℕ → Data, (∀ᶠ i in atTop,
      Tendsto (fun N => p.observe (regulated s i N)) atTop (𝓝 (x i))) ∧
      Tendsto x atTop (𝓝 (p.observe s.S)) := by
  obtain ⟨box, hb⟩ := s.limit
  have h j d := hb _ (select p.v j d) (select p.profiles.f j d) (p.profiles.ordered j d)
  refine ⟨fun i => p.observe (box i),?_,observe_limit p (fun j d => (h j d).2)⟩
  have hu : ∀ᶠ i in atTop, ∀ j d,
      Tendsto (fun N => regulated s i N _ (select p.v j d) (select p.profiles.f j d))
        atTop (𝓝 (box i _ (select p.v j d) (select p.profiles.f j d))) :=
    eventually_all.mpr fun j => eventually_all.mpr fun d => (h j d).1
  filter_upwards [hu] with i hi
  exact observe_limit p hi

theorem finite_bound (s : Selection R) (p : Packet M) {c : Data} {δ : ℝ}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, dist (p.observe (regulated s i N)) c ≤ δ) :
    dist (p.observe s.S) c ≤ δ := by
  obtain ⟨x,hx,hs⟩ := two_limits s p
  apply le_of_tendsto (hs.dist tendsto_const_nhds)
  filter_upwards [h,hx] with i hi hl
  exact le_of_tendsto (hl.dist tendsto_const_nhds) hi

#print axioms SectorFourth.regulated
#print axioms SectorFourth.observe_limit
#print axioms SectorFourth.two_limits
#print axioms SectorFourth.finite_bound

end SectorFourth
end
