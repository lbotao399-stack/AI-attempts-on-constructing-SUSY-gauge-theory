import EnergyPair.Pair
import EnergyPair.Bumps

/-!
# Physical spacelike data suffice on the Euclidean words

The first input is a local continuous representative of a buffered
two-field distribution, tested against two normalized compact probes.
The second is a weighted remainder identity for the value of that
representative at the chosen sites. Neither prescribes a cutoff limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

variable {x y : Spatial} {p q : Bool} {u v a : V} {r σ : ℝ} {m : ℕ} {R : H →L[ℂ] H}

theorem cast_sequence {D P : ℝ → H →L[ℂ] H}
    (h : D = P) (d : FieldApprox Z physicalUnit σ p P) :
    (h.symm ▸ d : FieldApprox Z physicalUnit σ p D).A = d.A := by
  cases h
  rfl

theorem compact_approx (hu : SingleParity F p u) (hσ : 0 < σ) (n : ℕ) :
    (C.approx hu physicalUnit hσ).A n =
    Z.fields.smear (C.label p u) (spacetimeBump (shortBump hσ n)) := by
  have ht : C.scaledPoint physicalUnit u = Z.pointSlice (C.label p u) physicalUnit :=
    funext fun _ => C.single hu _
  rw [show (C.approx hu physicalUnit hσ).A =
    (Z.pointApprox (C.label p u) physicalUnit hσ).A from cast_sequence ht _]
  simp only [ContinuumSector.pointApprox,physicalUnit,inv_one,one_mul]

def compactField (C : MultipletChart Z F) (p : Bool) (u : V)
    (x : Spatial) (b : ContDiffBump (0:Momentum)) :=
  (Z.fields.smear (C.label p u) (spacetimeBump b)).placed physicalUnit x

theorem ordered_compact (hu : SingleParity F p u) (hv : SingleParity F q v)
    (hσ : 0 < σ) (x y : Spatial) (r : ℝ) (n : ℕ) :
    ordered C hu hv hσ x y r n =
      (compactField C p u (r • x) (shortBump hσ n)).product
        (compactField C q v (r • y) (shortBump hσ n)) := by
  rw [ordered,compact_approx,compact_approx]
  rfl

/-- Near one pair of distinct spacelike sites, the physical two-field
matrix is represented by a continuous function of the two offsets.
No single domain or bump cutoff need work for all exterior states. -/
def spacelikeData (C : MultipletChart Z F) (x y : Spatial) (u v : V) (r : ℝ)
    (a : V) (m : ℕ) (R : H →L[ℂ] H) : Prop :=
  r • x ≠ r • y ∧ ∃ p q, SingleParity F p u ∧ SingleParity F q v ∧
    ∀ l k : List (EuclideanLetter ι), ∃ (W : Offset → ℂ) (U : Set Offset),
      U ∈ 𝓝 0 ∧ ContinuousOn W U ∧
      W 0 = C.point a (J.buffered (Z.euclideanWord l)) (J.buffered (Z.euclideanWord k)) +
        ⟪heat J m (Z.euclideanWord l),R (heat J m (Z.euclideanWord k))⟫_ℂ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ b : ContDiffBump (0:Momentum), b.rOut < ε →
        ⟪(J.buffered (Z.euclideanWord l) : H),
          ((compactField C p u (r • x) b).act
            ((compactField C q v (r • y) b).act (J.buffered (Z.euclideanWord k))) : H)⟫_ℂ =
            doubleAverage b W

theorem from_spacelike (h : spacelikeData C x y u v r a m R) :
    pairSource C x y u v r a m R := by
  obtain ⟨hne,p,q,hu,hv,h⟩ := h
  obtain ⟨s,hs,b,hb⟩ := spaced_family hne
  refine ⟨p,q,hu,hv,s,hs,b,hb,?_⟩
  intro l k
  obtain ⟨W,U,hU,hW,e,ε,hε,hbump⟩ := h l k
  rw [← e]
  refine (double_limit hs hU hW).congr' ?_
  filter_upwards [(shortBump_limit hs).eventually (gt_mem_nhds hε)] with n hn
  rw [ordered_compact]
  exact (hbump _ hn).symm

theorem all_cuts (h : spacelikeData C x y u v r a m R) (c : ℝ) (hc : 0 < c) :
    C.linePair physicalUnit x y u v r c = C.full a c + J.restore m R c := by
  exact sub_eq_iff_eq_add'.mp (identify C (from_spacelike C h) hc)

theorem uniform_bound {b : ℝ} (h : spacelikeData C x y u v r a m R) (hb : ‖R‖ ≤ b)
    (c : ℝ) (hc : 0 < c) :
    ‖J.lower m (C.linePair physicalUnit x y u v r c - C.full a c)‖ ≤ b := by
  rw [identify_weighted C (from_spacelike C h) hc]
  exact (compress_contracts _ _ (J.cut_band _).contraction).trans hb

#print axioms XuGap.EnergyPair.cast_sequence
#print axioms XuGap.EnergyPair.compact_approx
#print axioms XuGap.EnergyPair.compactField
#print axioms XuGap.EnergyPair.ordered_compact
#print axioms XuGap.EnergyPair.spacelikeData
#print axioms XuGap.EnergyPair.from_spacelike
#print axioms XuGap.EnergyPair.all_cuts
#print axioms XuGap.EnergyPair.uniform_bound

end XuGap.EnergyPair
