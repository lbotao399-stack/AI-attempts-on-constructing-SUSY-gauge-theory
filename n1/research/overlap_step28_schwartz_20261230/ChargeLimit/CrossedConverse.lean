import ChargeLimit.FixedConverse
import ChargeLimit.FaceExchange
import ChargeLimit.FaceIdentity

/-! A reference configuration with separated spatial coordinates
and zero real times lies on the common face. For every sufficiently
small positive angle, a neighborhood on that face determines the
comparison throughout both Euclidean charts. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction
variable {k : ℕ} {i j : Fin k} {D : Data} {l : Fin k → Paper.Field} {θ : ℝ}

def seed (k : ℕ) : Points k := fun a => WithLp.toLp 2 ![0,0,-(a.val:ℝ),0]

lemma seed_region (k : ℕ) : seed k ∈ Wedge.region k true := by
  intro i j hij
  simpa [seed,Wedge.way] using hij

lemma seed_slice (j : Fin k) : ∃ p : Points k, tied j 1 0 (seed k) = euclidean p := by
  refine ⟨fun a => WithLp.toLp 2 ![0,0,-(a.val:ℝ),(date j a:ℝ)],?_⟩
  funext a μ
  fin_cases μ <;> simp [seed,tied,layer,shifted,euclidean]
  ring

def overlap (i j : Fin k) (θ : ℝ) := window θ id ∩ window (-θ) (Equiv.swap i j)

lemma seed_overlap (hij : i.val+1=j.val) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), tied j 1 0 (seed k) ∈ overlap i j θ := by
  have hw : ∀ x ∈ ({seed k} : Set (Points k)), InWedge i j x := by
    rintro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    simpa only [InWedge,Wedge.way,if_true,one_mul] using seed_region k i j (by omega)
  filter_upwards [small_windows hij zero_lt_one isCompact_singleton hw] with θ h
  obtain ⟨hl,hr⟩ := h _ (Set.mem_singleton _)
  refine ⟨hl,?_⟩
  change Wedge.move _ (tied j 1 0 (seed k) ∘ Equiv.swap i j) ∈ tube k
  rw [tied_swap hij]
  exact hr

lemma cross_patch (hd : Envelope D) (hr : RowChecks D.moment) (hij : i.val+1=j.val)
    (ha : FixedOrder D l θ) (hb : FixedOrder D (l ∘ Equiv.swap i j) (-θ))
    (hs : tied j 1 0 (seed k) ∈ overlap i j θ) : Crossed D l i j θ := by
  have ho : IsOpen (overlap i j θ) :=
    (window_open θ id).inter (window_open (-θ) (Equiv.swap i j))
  have hc : Chords (overlap i j θ) :=
    Chords.inter (window_chords θ id) (window_chords (-θ) (Equiv.swap i j))
  have ht : Continuous (fun x => tied j 1 0 x) :=
    (tied_continuous j 1).comp (continuous_const.prodMk continuous_id)
  obtain ⟨p,hp⟩ := seed_slice j
  intro x hx hy
  have h1 := (euclidean_window θ id x).mpr hx
  have h2 := (euclidean_window (-θ) (Equiv.swap i j) x).mpr hy
  rw [← along_eq hd.regular l _ _ _ h1,← along_eq hd.regular _ _ _ _ h2]
  refine face_identity ho hc
    ((along_diff hd.regular l θ id).mono Set.inter_subset_left)
    (((along_diff hd.regular _ _ _).mono Set.inter_subset_right).const_mul _)
    hp hs ?_ ⟨h1,h2⟩
  filter_upwards [(Wedge.region_open _ _).mem_nhds (seed_region k),
    ht.continuousAt.eventually (ho.mem_nhds hs)] with v hv hv'
  exact jost_exchange hd hr.exchange hij ha hb hv hv'.1 hv'.2

theorem recover_crossed (hd : Envelope D) (hr : RowChecks D.moment) (k : ℕ) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ (i j : Fin k), i.val+1=j.val →
      ∀ l : Fin k → Paper.Field, Crossed D l i j θ := by
  have hn : Tendsto (fun θ : ℝ => -θ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i.val+1=j.val
  · filter_upwards [seed_overlap hij,(recover_fixed hd hr k).filter_mono nhdsWithin_le_nhds,
      hn.eventually (recover_fixed hd hr k)] with θ hs ha hb
    exact fun _ l => cross_patch hd hr hij (ha l) (hb _) hs
  exact Eventually.of_forall fun _ h => (hij h).elim

end ChargeLimit.Rotation
