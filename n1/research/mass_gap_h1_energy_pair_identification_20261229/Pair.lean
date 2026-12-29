import EnergyPair.Density
import EnergyPair.Samples

/-!
# Ordered pairs at the original sites

The only identity supplied to the transfer theorem concerns the limit of
honest ordered smooth-domain products between buffered Euclidean words.
In particular the source does not mention a cutoff, linePair, or a limit
of products with a third projection between their two factors.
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


def wordLaw (C : MultipletChart Z F) (A : ℕ → CoreField J.resolution.smooth)
    (a : V) (m : ℕ) (R : H →L[ℂ] H) : Prop :=
  ∀ l r, Tendsto (fun n =>
    ⟪(J.buffered (Z.euclideanWord l) : H),
      ((A n).act (J.buffered (Z.euclideanWord r)) : H)⟫_ℂ) atTop
    (𝓝 (C.point a (J.buffered (Z.euclideanWord l)) (J.buffered (Z.euclideanWord r)) +
      ⟪heat J m (Z.euclideanWord l),R (heat J m (Z.euclideanWord r))⟫_ℂ))

theorem weighted_corner {A : ℕ → CoreField J.resolution.smooth} {k m : ℕ} {K : ℝ}
    {P : ℝ → H →L[ℂ] H} {a : V} {R : H →L[ℂ] H}
    (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    (w : wordLaw C A a m R) {c : ℝ} (hc : 0 < c) :
    J.lower m (P c - C.full a c) = compressed (J.cut c) R := by
  have h : wordIdentity C (heatLimit J P) a m R := by
    intro l r
    apply tendsto_nhds_unique (entry_limit (product_limit g lim) _ _)
    exact (w l r).congr' (Eventually.of_forall fun n => (product_entry J (A n) _ _).symm)
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have e := word_dense C h (J.read (undoBuffer c) (J.damp m x))
    (J.read (undoBuffer c) (J.damp m y))
  rw [recover_corner g lim,J.buffered_cut,J.buffered_cut,undo_damped,undo_damped,
    ← origin_cut C a hc] at e
  rw [J.lower_eq,compressed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← damp_hermitian,← (J.cut_band c).hermitian,ContinuousLinearMap.sub_apply,
    inner_sub_right,e,add_sub_cancel_left]

theorem restored_corner {A : ℕ → CoreField J.resolution.smooth} {k m : ℕ} {K : ℝ}
    {P : ℝ → H →L[ℂ] H} {a : V} {R : H →L[ℂ] H}
    (g : ∀ n, SliceGrowth ((A n).corner physicalUnit) k K)
    (lim : ∀ c, Tendsto (fun n => (A n).corner physicalUnit c) atTop (𝓝 (P c)))
    (w : wordLaw C A a m R) {c : ℝ} (hc : 0 < c) :
    P c - C.full a c = J.restore m R c := by
  have h := congrArg (fun D => J.restore m D c)
    ((weighted_corner C g lim w hc).trans (J.lower_restore R m hc).symm)
  have u := coherent_of_limit A lim hc le_rfl
  have v := origin_coherent C a hc le_rfl
  have z := J.restore_coherent m R hc le_rfl
  simp only [physicalUnit,mul_one] at u v z
  change J.restore m (J.lower m (P c - C.full a c)) c =
    J.restore m (J.lower m (J.restore m R c)) c at h
  rw [J.restore_lower _ _ hc,J.restore_lower _ _ hc,z] at h
  rw [compressed,mul_sub,sub_mul] at h
  exact (congrArg₂ (· - ·) u v).symm.trans h

variable {x y : Spatial} {p q : Bool} {u v : V} {r σ : ℝ}

def ordered (C : MultipletChart Z F) (hu : SingleParity F p u) (hv : SingleParity F q v)
    (hσ : 0 < σ) (x y : Spatial) (r : ℝ) (n : ℕ) : CoreField J.resolution.smooth :=
  (((C.approx hu physicalUnit hσ).A n).placed physicalUnit (r • x)).product
    (((C.approx hv physicalUnit hσ).A n).placed physicalUnit (r • y))

theorem ordered_growth (hu : SingleParity F p u) (hv : SingleParity F q v)
    (hσ : 0 < σ) {b : ContDiffBump (0:ℝ)} (hs : 6*(σ+b.rOut) < ‖r • y - r • x‖) :
    ∃ k K, ∀ n, SliceGrowth ((ordered C hu hv hσ x y r n).corner physicalUnit) k K := by
  exact (pair_samples (C.approx hu physicalUnit hσ) (C.approx hv physicalUnit hσ) hs).1

theorem ordered_limit (hu : SingleParity F p u) (hv : SingleParity F q v)
    (hσ : 0 < σ) {b : ContDiffBump (0:ℝ)} (hs : 6*(σ+b.rOut) < ‖r • y - r • x‖)
    (c : ℝ) :
    Tendsto (fun n => (ordered C hu hv hσ x y r n).corner physicalUnit c) atTop
      (𝓝 (C.linePair physicalUnit x y u v r c)) :=
  (C.approx hu physicalUnit hσ).pair_limit (C.approx hv physicalUnit hσ) hs c

/-- One separated shrinking family suffices. No independence of its
radius cap or time bump is required as an additional input. -/
def pairSource (C : MultipletChart Z F) (x y : Spatial) (u v : V) (r : ℝ)
    (a : V) (m : ℕ) (R : H →L[ℂ] H) : Prop :=
  ∃ (p q : Bool) (hu : SingleParity F p u) (hv : SingleParity F q v)
    (σ : ℝ) (hσ : 0 < σ) (b : ContDiffBump (0:ℝ)),
    6*(σ+b.rOut) < ‖r • y - r • x‖ ∧ wordLaw C (ordered C hu hv hσ x y r) a m R

theorem identify {a : V} {m : ℕ} {R : H →L[ℂ] H}
    (h : pairSource C x y u v r a m R) {c : ℝ} (hc : 0 < c) :
    C.linePair physicalUnit x y u v r c - C.full a c = J.restore m R c := by
  obtain ⟨p,q,hu,hv,σ,hσ,b,hs,w⟩ := h
  obtain ⟨k,K,g⟩ := ordered_growth C hu hv hσ hs
  exact restored_corner C g (ordered_limit C hu hv hσ hs) w hc

theorem identify_weighted {a : V} {m : ℕ} {R : H →L[ℂ] H}
    (h : pairSource C x y u v r a m R) {c : ℝ} (hc : 0 < c) :
    J.lower m (C.linePair physicalUnit x y u v r c - C.full a c) = compressed (J.cut c) R := by
  rw [identify C h hc,J.lower_restore _ _ hc]

theorem unique {a : V} {m : ℕ} {R R' : H →L[ℂ] H}
    (h : pairSource C x y u v r a m R) (h' : pairSource C x y u v r a m R') :
    R = R' := by
  apply J.restore_ext m
  intro c hc
  exact (identify C h hc).symm.trans (identify C h' hc)

#print axioms XuGap.EnergyPair.wordLaw
#print axioms XuGap.EnergyPair.weighted_corner
#print axioms XuGap.EnergyPair.restored_corner
#print axioms XuGap.EnergyPair.ordered
#print axioms XuGap.EnergyPair.ordered_growth
#print axioms XuGap.EnergyPair.ordered_limit
#print axioms XuGap.EnergyPair.pairSource
#print axioms XuGap.EnergyPair.identify
#print axioms XuGap.EnergyPair.identify_weighted
#print axioms XuGap.EnergyPair.unique

end XuGap.EnergyPair
