-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonRawSiteBounds
import OctoberEndpoints

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.OPE.Orbits YM.FullVolume YM.Lattice YM.Extraction
open Filter Set Metric YMReview.Acceptance
open scoped Topology ContDiff

/-- Both limits use the accepted table and one family of smooth period rows. The UV
    statement allows arbitrary prescribed lattice sites approaching the physical point.
    The compact outer limit includes coordinate ties between distinct insertions. -/
theorem projected_raw_sites {g : GaugeGroup} {hg : g.IsSimple} {C : Family g.core}
    {o : Extraction.Order} {S : Table C.book} (F : Final C o S)
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (A : Accepted hg F) (h : FixedBounds C) {n : ℕ} (v : Fin n → C.book.Token) :
    ∃ f : ℕ → YM.Points n → ℂ,
      (∀ p, ContDiffOn ℝ ∞ (f p) (NoHit C.S p n)) ∧
      (∀ p (l : List (Reach n)), Cluster C .full p n
        (fun N => squall (C.S.a N) l (fun u => (wilsonFamily C).finiteMoment N p v (wrap _ ∘ u)))
        (derive (f p) (l.map Reach.where_))) ∧
      (∀ p (x : YM.Points n), x ∈ NoHit C.S p n → ∀ (q : ℕ → Positions n) (s : ℕ → ℕ),
        Tendsto s atTop atTop → Tendsto (fun i => tag (C.S.a (s i)) (q i)) atTop (𝓝 x) →
        Tendsto (fun i => (wilsonFamily C).finiteMoment (s i) p v (wrap _ ∘ q i)) atTop (𝓝 (f p x))) ∧
      Meets (conf n) (fun k => f (o.per k)) ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v)) ∧
      (∀ K : Set (YM.Points n), IsCompact K → K ⊆ conf n → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ q : Positions n, tag (C.S.a N) q ∈ K →
          dist ((wilsonFamily C).finiteMoment N (o.per k) v (wrap _ ∘ q))
            ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v) (tag (C.S.a N) q)) < ε) := by
  choose f hSmooth hTest hDer using fun p => A.lattice.positions_uv p n v
  have row (p) : Cluster C .full p n (fun N => lifted C N p v) (f p) := (hDer p []).1
  have outer := raw_rows_meet h v row F.room.generic F.room.kernel.smooth
  have target (x : YM.Points n) (hx : x ∈ conf n) : S.read x v =
      (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v) x :=
    (S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hx v).symm
  have public_outer : Meets (conf n) (fun k => f (o.per k))
      ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v)) := by
    refine ⟨outer.continuousOn.congr (fun x hx => (target x hx).symm),fun K hK hk ε hε => ?_⟩
    filter_upwards [outer.uniform K hK hk ε hε] with k hk x hx
    rw [← target x (hK hx)]; exact hk x hx
  refine ⟨f,hSmooth,?_,?_,public_outer,?_⟩
  · intro p l
    simp_rw [A.lattice.finite_moments]
    exact (hDer p l).1
  · intro p x hx q s hs ht
    simp_rw [A.lattice.finite_moments]
    exact (row p).2 x hx q s hs ht
  intro K hk hK ε hε
  filter_upwards [o.per.cofinal.eventually (room C.S hk),public_outer.uniform K hK hk _ (half_pos hε)] with k hkInside hOuter
  have hNo : K ⊆ NoHit C.S (o.per k) n := fun x hx => (no_wrap_hit C.S (hkInside hx)).2 (hK hx)
  filter_upwards [raw_grid_uniform (row (o.per k)) hk hNo _ (half_pos hε)] with N hN q hq
  rw [A.lattice.finite_moments]
  exact lt_of_le_of_lt (dist_triangle _ (f (o.per k) (tag (C.S.a N) q)) _)
    ((add_lt_add (hN q hq) (hOuter _ hq)).trans_eq (add_halves ε))

/-- The period threshold can be chosen before the convergent lattice-site paths.
    Arity, quotient fields, centers, and positive tolerances may all vary with j. -/
theorem physical_moving_raw_sites {g : GaugeGroup} {hg : g.IsSimple} {C : Family g.core}
    {o : Extraction.Order} {S : Table C.book} (F : Final C o S)
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (A : Accepted hg F) (h : FixedBounds C) (props : (hierarchy F Q).Properties o.per)
    (n : ℕ → ℕ) (fields : ∀ j, Fin (n j) → (hierarchy F Q).Tag)
    (x : ∀ j, YM.Points (n j)) (sep : ∀ j, x j ∈ conf (n j))
    (ε : ℕ → ℝ) (err : ∀ j, 0 < ε j) :
    ∃ (v : ∀ j, Fin (n j) → C.book.Token) (q : ℕ → ℕ),
      (∀ j, (hierarchy F Q).project ∘ v j = fields j) ∧ StrictMono q ∧
      ∀ j k, q j ≤ k → ∀ u : ℕ → Positions (n j),
        Tendsto (fun N => tag (C.S.a N) (u N)) atTop (𝓝 (x j)) →
        ∃ N : ℕ, ∀ m ≥ N,
          dist ((wilsonFamily C).finiteMoment m (o.per k) (v j) (wrap _ ∘ u m))
            ((hierarchy F Q).correlation none (fields j) (x j)) < ε j := by
  choose v hV using fun j i => props.reconstruction.represents (fields j i)
  have represents (j) : (hierarchy F Q).project ∘ v j = fields j := funext (hV j)
  choose f _smooth _differences row outer _compact using fun j => projected_raw_sites F Q A h (v j)
  have volumes (j) : ∀ᶠ k in atTop, x j ∈ NoHit C.S (o.per k) (n j) ∧
      dist (f j (o.per k) (x j)) ((hierarchy F Q).correlation none (fields j) (x j)) < ε j / 2 := by
    filter_upwards [o.per.cofinal.eventually (room C.S (isCompact_singleton (x:=x j))),
      (outer j).uniform {x j} (singleton_subset_iff.mpr (sep j)) isCompact_singleton _ (half_pos (err j))] with k hI hO
    exact ⟨(no_wrap_hit C.S (hI (mem_singleton _))).2 (sep j),represents j ▸ hO (x j) (mem_singleton _)⟩
  choose b hb using fun j => eventually_atTop.mp (volumes j)
  let q : ℕ → ℕ := Nat.rec (b 0) (fun j prev => max (b (j+1)) (prev+1))
  have strict : StrictMono q := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (q j)).trans_le (le_max_right ..)
  have floor (j : ℕ) : b j ≤ q j := by cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left ..
  refine ⟨v,q,represents,strict,?_⟩
  intro j k hk u hu
  obtain ⟨hNo,hO⟩ := hb j k ((floor j).trans hk)
  apply eventually_atTop.mp
  filter_upwards [Metric.tendsto_nhds.mp (row j (o.per k) (x j) hNo u id tendsto_id hu) _ (half_pos (err j))] with m hM
  exact (dist_triangle _ (f j (o.per k) (x j)) _).trans_lt ((add_lt_add hM hO).trans_eq (add_halves (ε j)))

/-- The physical fields on the funded hierarchy have raw Wilson representatives
    converging locally uniformly through every noncoincident configuration. -/
theorem funded_raw_wilson_compacts (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    let C := (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family
    ∀ o : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book) (F : Final C (o.refine q) S)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
      Accepted hg F ∧ (hierarchy F Q).Properties (o.refine q).per ∧ (hierarchy F Q).Contacts ∧
      YMReview.OPE.CommonOPE (hierarchy F Q) ∧
      ∀ (n : ℕ) (fields : Fin n → (hierarchy F Q).Tag), ∃ v : Fin n → C.book.Token,
        (hierarchy F Q).project ∘ v = fields ∧
        ∀ K : Set (YM.Points n), IsCompact K → K ⊆ conf n → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ u : Positions n, tag (C.S.a N) u ∈ K →
            dist ((wilsonFamily C).finiteMoment N ((o.refine q).per k) v (wrap _ ∘ u))
              ((hierarchy F Q).correlation none fields (tag (C.S.a N) u)) < ε := by
  let R := Independent.fundedRun (GaugeGroup.coreSimple hg) hb
  obtain ⟨_,_,orders⟩ := from_construction_run g hg b hb
  intro C o
  obtain ⟨q,_,S,F,Q,_,_,_,accepted,_,props,contacts,common,_⟩ := orders o
  refine ⟨q,S,F,Q,accepted,props,contacts,common,?_⟩
  intro n fields
  choose v hV using fun i => props.reconstruction.represents (fields i)
  have represents : (hierarchy F Q).project ∘ v = fields := funext hV
  obtain ⟨_,_,_,_,_,H⟩ := projected_raw_sites F Q accepted (genuine R (GaugeGroup.coreSimple hg)) v
  exact ⟨v,represents,represents ▸ H⟩

end OctoberRecovery
#print axioms OctoberRecovery.projected_raw_sites
#print axioms OctoberRecovery.physical_moving_raw_sites
#print axioms OctoberRecovery.funded_raw_wilson_compacts
