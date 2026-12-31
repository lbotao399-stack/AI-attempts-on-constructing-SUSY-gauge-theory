import OriginalFields.Endpoint

/-! The finite alphabet does not change as the grid of times grows. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

theorem under_chain (g : Grid D) (f : FiniteTail D) (a : FieldNodes.Positive w)
    (ar : radius w M) (hp : 0 < M) {q : ℕ} {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ D.a₀)
    (hq : M + D.a₀ + 1 ≤ q * D.a₀) (k : ℕ) :
    plainUnder D (front D w (tick D.a₀ r k)) (front D w r) (back D w (q*D.a₀-r)) := by
  obtain ⟨d,hd,t⟩ := collar (tr := tr) ar a
  obtain ⟨A,labels⟩ := uses_list w
  filter_upwards [long_mesh g M q k,f A] with i m h ε hε
  obtain ⟨hm,J,hk,hl⟩ := m
  obtain ⟨η,hη,u⟩ := error_scale J hε
  have z : ∀ j ≤ J, Strict tr i 0 d Set.univ (pushed (tick D.a₀ r j) w) := by
    intro j hj
    obtain ⟨v,s⟩ := mesh_range g hr hu hq hl j hj
    exact t i _ v s
  filter_upwards [plain_mesh h labels g hd z hη k hk,grid_fits g] with N b x
  unfold plainDiag at b
  rw [ordinary_endpoint g ar hp hr hu hq hl hm x] at b
  exact b.trans (add_le_add_left u _)

theorem ReadsPlain.endpoint (r : ReadsPlain D S) (g : Grid D) (f : FiniteTail D)
    (a : FieldNodes.Positive w) (ar : radius w M) (hp : 0 < M)
    {q : ℕ} (hq : M + D.a₀ + 1 ≤ q * D.a₀) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ D.a₀)
    (k : ℕ) :
    (FieldNodes.val S (front D w (tick D.a₀ s k))).re ≤
      max (FieldNodes.val S (front D w s)).re (FieldNodes.val S (back D w (q*D.a₀-s))).re := by
  have hd := g.pos
  exact r.under (front_ordered _ a (by unfold tick; positivity))
    (front_ordered _ a hs) (back_ordered _ a.1 ar (by linarith))
    (under_chain g f a ar hp hs hu hq k)

theorem ReadsPlain.diagonal (r : ReadsPlain D S) (g : Grid D) (h : FiniteTail D)
    (a : FieldNodes.PointClauses S P o) (e : FieldNodes.Positive w) :
    ∃ C : ℝ, ∀ t ≥ 0, (FieldNodes.val S (front D w t)).re ≤ C := by
  obtain ⟨M,hp,ar⟩ := radius_of e.1
  obtain ⟨q,hq,_⟩ := g.cells (M + D.a₀ + 1)
  have b (s : ℝ) (hs : s ∈ Set.Icc 0 D.a₀) :
      FieldNodes.Ordered (pushed (-s) (reflW D.θ 0 w) ++ pushed s w) := by
    rw [← pushed_reflect]
    exact front_ordered D e hs.1
  have c (s : ℝ) (hs : s ∈ Set.Icc (q*D.a₀-D.a₀) (q*D.a₀)) :
      FieldNodes.Ordered (pushed (-s) w ++ pushed s (reflW D.θ 0 w)) :=
    back_ordered D e.1 ar (by linarith [hs.1])
  obtain ⟨C,u⟩ := blocks_bound a isCompact_Icc (reflect_ordered D e.1) e.1 b
  obtain ⟨E,v⟩ := blocks_bound a isCompact_Icc e.1 (reflect_ordered D e.1) c
  refine ⟨max C E,fun t ht => ?_⟩
  obtain ⟨s,k,hs,hu,rfl⟩ := decompose_time g.pos ht
  apply (r.endpoint g h e ar hp hq.le hs hu k).trans
  refine max_le_max ((Complex.re_le_norm _).trans ?_) ((Complex.re_le_norm _).trans ?_)
  · rw [TimeForms.front,doubled,pushed_reflect]
    exact u s ⟨hs,hu⟩
  exact v _ ⟨by linarith,by linarith⟩

#print axioms OriginalFields.under_chain
#print axioms OriginalFields.ReadsPlain.endpoint
#print axioms OriginalFields.ReadsPlain.diagonal

end OriginalFields
end
