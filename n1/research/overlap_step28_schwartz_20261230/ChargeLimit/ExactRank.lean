import ChargeLimit.RankBound
import ChargeLimit.VacuumProjection

/-! The least numerical rank equals the number of distinct ordered
component tables up to null sets. The equivalence also detects the
absence of a finite decomposition. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.GNS
open Physical Ordered
variable {k j : ℕ} {b : Word → ℂ}

lemma RankAtMost.mono (hr : RankAtMost b j) (hj : j ≤ k) : RankAtMost b k := by
  obtain ⟨v,hv,he⟩ := hr
  let e := Fin.castLE hj
  have hi : Function.Injective e := Fin.castLE_injective hj
  let u := Function.extend e v (fun _ => 0)
  have hu (i : Fin k) : u i ∈ compactSums := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := h
      rw [show u (e l) = v l from hi.extend_apply _ _ _]
      exact hv l
    rw [show u i = 0 from Function.extend_apply' _ _ i h]
    exact compactSums.zero_mem
  refine ⟨u,hu,?_⟩
  intro w hw
  obtain ⟨a,ha⟩ := he w hw
  let c := Function.extend e a (fun _ => 0)
  have hx : ∑ l, a l • v l = ∑ i, c i • u i := by
    apply Fintype.sum_of_injective e hi
    · intro i hn
      rw [show c i = 0 from Function.extend_apply' _ _ i hn,zero_smul]
    · intro l
      rw [show c (e l) = a l from hi.extend_apply _ _ _,
        show u (e l) = v l from hi.extend_apply _ _ _]
  exact ⟨c,by rwa [← hx]⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}

theorem evaluation_rank {ι : Type} [Fintype ι] (M : ι → Word → ℂ)
    (h : ∀ v ∈ compactSums, (∀ i, readSum (M i) v = 0) → Vanishes b v) :
    RankAtMost b (Fintype.card ι) := by
  let A := LinearMap.pi (fun i => readSum (M i))
  let V := compactSums.map A
  let d := Module.finrank ℂ V
  let B := Module.finBasis ℂ V
  have hd : d ≤ Fintype.card ι := by
    rw [← Module.finrank_pi ℂ]
    exact V.finrank_le
  have hb (i : Fin d) : ∃ v ∈ compactSums, A v = B i := (B i).property
  choose v hv he using hb
  refine RankAtMost.mono (j:=d) ⟨v,hv,?_⟩ hd
  intro w hw
  let x : V := ⟨A (ket w),ket w,compact_ket hw,rfl⟩
  let a (i : Fin d) := B.repr x i
  refine ⟨a,h _ (compactSums.sub_mem (compact_ket hw)
    (compactSums.sum_mem fun i _ => compactSums.smul_mem _ (hv i))) ?_⟩
  have hx : A (ket w - ∑ i, a i • v i) = 0 := by
    rw [map_sub,map_sum,sub_eq_zero]
    simp only [map_smul,he]
    have hf := congrArg V.subtype (B.sum_repr x)
    simp only [map_sum,map_smul] at hf
    exact hf.symm
  intro i
  exact congrFun hx i

theorem CompactMean.rank_iff (h : CompactMean P (fun s => (D s).moment) b)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) : RankAtMost b k ↔ AtMostTables P D k := by
  refine ⟨rank_bound h.dominates hs,?_⟩
  rintro ⟨U,hU,hk,hu⟩
  let V := {u ∈ U | ∃ s, (D s).key = u}
  haveI := hU.to_subtype
  haveI : Fintype (↥V) := (hU.subset (show V ⊆ U from fun _ he => he.1)).fintype
  choose r hr using fun v : ↥V => v.property.2
  have hv : Fintype.card (↥V) ≤ k := by
    rw [← Nat.card_eq_fintype_card]
    let i : ↥V → ↥U := fun v => ⟨_,v.property.1⟩
    exact (Nat.card_le_card_of_injective i (fun _ _ he =>
      Subtype.ext (congrArg (fun u : ↥U => u.val) he))).trans hk
  refine RankAtMost.mono (evaluation_rank (fun i => (D (r i)).moment) ?_) hv
  intro u hg hz
  apply (h.vanishes hs hg).mpr
  filter_upwards [hu] with s he
  let i : ↥V := ⟨_,he,s,rfl⟩
  have hm : (D s).moment = (D (r i)).moment := funext fun w =>
    ((key_eq.mp (hr i).symm) w.length).moment w
  rw [hm]
  exact hz i

end ChargeLimit.GNS
