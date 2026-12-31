import SectorGap.DipoleTotals
import SectorGap.FinitePrice

/-!
# The base readings at the finite regulator

Use exactly the two positions at time minus one and plus one, for
all entries. Point.layers removes the cutoff first, then the period,
then the smearing width. There is no point insertion at finite cutoff.
-/

noncomputable section
open scoped Topology
open Filter GoT LatticeGap LatticeDag LatticeDag.FieldNodes
namespace SectorGap.Dipole

variable {tr : Trajectory} {R : Renormalization tr}

def regulated (s : Selection R) (o : Ops) (z : Point.Stage) : Form :=
  fun V W => Point.sample (R.sub s.p s.c s.hp s.hc) z 2 (Point.axis (-1) 1) ![V,o.star W]

theorem cofinal : NeBot Point.layers := by
  rw [← frequently_true_iff_neBot,Point.layers,frequently_curry_iff]
  apply Eventually.frequently
  apply Eventually.of_forall
  intro _
  rw [frequently_curry_iff]
  exact (Eventually.of_forall fun _ => (frequently_true_iff_neBot (atTop : Filter ℕ)).mpr inferInstance).frequently

theorem regulation {s : Selection R} {o : Ops} {G : Points} (pt : PointClauses s.S G o) :
    Tendsto (regulated s o) Point.layers (𝓝 (kernel G o)) := by
  refine tendsto_pi_nhds.mpr fun V => tendsto_pi_nhds.mpr fun W => ?_
  exact Point.sample_limit s.limit pt (Point.axis_order (by norm_num : (-1:ℝ) < 1)) ![V,o.star W]

variable {α ι : Type} [Fintype ι] {F : Filter α} {K : Form} {g : α → Form}

theorem total_limit (h : Tendsto g F (𝓝 K)) (u : ι → Label) :
    Tendsto (fun i => total (g i) u) F (𝓝 (total K u)) := by
  refine tendsto_finset_sum _ ?_
  intro j _
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (u j)) (u j))

theorem cross_limit (h : Tendsto g F (𝓝 K)) (u v : ι → Label) :
    Tendsto (fun i => cross (g i) u v) F (𝓝 (cross K u v)) :=
  tendsto_finset_sum _ fun j _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (u j)) (v j)

theorem ceiling [NeBot F] {f : α → ℝ} {x : ℝ} (h : Tendsto f F (𝓝 x)) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ i in F, f i ≤ ε) ↔ x ≤ 0 := by
  constructor
  · intro u
    by_contra! n
    exact (not_le.mpr (half_lt_self n)) (le_of_tendsto_of_frequently h (u _ (half_pos n)))
  intro u ε he
  exact ((h.eventually_lt_const (lt_of_le_of_lt u he)).mono fun _ t => t.le).frequently

/-- The 24 current defects alone. The half multiplet is still
needed if using just this test. -/
def price (s : Selection R) (o : Ops) (n : Names) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ z in Point.layers, total (regulated s o z) (defect o n) ≤ ε

theorem price_iff {s : Selection R} {o : Ops} {G : Points} (pt : PointClauses s.S G o) (n : Names) :
    price s o n ↔ cost G o n ≤ 0 := by
  letI := cofinal
  exact ceiling (total_limit (regulation pt) (defect o n))

end SectorGap.Dipole

#print axioms SectorGap.Dipole.cofinal
#print axioms SectorGap.Dipole.regulation
#print axioms SectorGap.Dipole.total_limit
#print axioms SectorGap.Dipole.cross_limit
#print axioms SectorGap.Dipole.ceiling
#print axioms SectorGap.Dipole.price_iff
