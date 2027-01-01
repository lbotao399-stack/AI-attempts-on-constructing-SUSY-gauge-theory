import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Actual original finite physical compact Borel selector arithmetic/topology core, one dependency closure. -/

/-! Elementary compact graph Borel selector core for literal
old finite physical compact frame cost. Countable closed-ball
tests, no measurable-gauge or arbitrary choice oracle. -/
namespace Step17Source.Occupied.HardTwo
open Set Filter TopologicalSpace Metric
noncomputable section
variable {K X:Type*}
variable [TopologicalSpace K][CompactSpace K][T2Space K]
variable [MetricSpace X][CompactSpace X]

/-- Radius 1/(r+1) on newest cons after r existing indices. -/
def actualOldClosedBallList432(d:ℕ→X):List ℕ→Set X
  | []=>univ
  | j::l=>closedBall (d j) (1/((l.length:ℝ)+1)) ∩ actualOldClosedBallList432 d l

theorem actualOldClosedBallListClosed432(d:ℕ→X)(l:List ℕ):
    IsClosed (actualOldClosedBallList432 d l):=by
  induction l with
  | nil=>exact isClosed_univ
  | cons j l ih=>exact isClosed_closedBall.inter ih

def actualOldCompactGraphHit432(A:K→Set X)(d:ℕ→X)(l:List ℕ):Set K:=
  {k|(A k∩actualOldClosedBallList432 d l).Nonempty}

theorem actualOldCompactGraphHitClosed432(A:K→Set X)
    (hA:IsClosed {(p:K×X)|p.2∈A p.1})(d:ℕ→X)(l:List ℕ):
    IsClosed (actualOldCompactGraphHit432 A d l):=by
  let C : Set (K×X):={p|p.2∈A p.1} ∩ Prod.snd⁻¹' actualOldClosedBallList432 d l
  have hC:IsClosed C:=hA.inter ((actualOldClosedBallListClosed432 d l).preimage continuous_snd)
  have he:actualOldCompactGraphHit432 A d l=Prod.fst '' C:=by
    ext k
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(k,x),hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,hp⟩
  rw [he]
  exact (hC.isCompact.image continuous_fst).isClosed

/-- Original global argmin has closed graph without assuming
continuity of an externally selected minimizer. -/
def actualOldContinuousCompactArgmin432(F:K→X→ℝ)(k:K):Set X:=
  {x|∀y:X,F k x≤F k y}

theorem actualOldContinuousCompactArgminClosed432(F:K→X→ℝ)
    (hF:Continuous (fun p:K×X=>F p.1 p.2)):
    IsClosed {(p:K×X)|p.2∈actualOldContinuousCompactArgmin432 F p.1}:=by
  have he:{(p:K×X)|p.2∈actualOldContinuousCompactArgmin432 F p.1}=
      ⋂y:X,{p:K×X|F p.1 p.2≤F p.1 y}:=by
    ext p
    simp [actualOldContinuousCompactArgmin432]
  rw [he]
  apply isClosed_iInter
  intro y
  exact isClosed_le hF (hF.comp (continuous_fst.prodMk continuous_const))

theorem actualOldContinuousCompactArgminNonempty432(F:K→X→ℝ)
    [Nonempty X](hF:Continuous (fun p:K×X=>F p.1 p.2))(k:K):
    (actualOldContinuousCompactArgmin432 F k).Nonempty:=by
  have hC:Continuous (F k):=hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,_,hx⟩:=isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set X).Nonempty) hC.continuousOn
  exact ⟨x,fun y=>hx (Set.mem_univ y)⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactGraphHitClosed432
#print axioms Step17Source.Occupied.HardTwo.actualOldContinuousCompactArgminClosed432


/-! Exact countable nested closed-ball Borel selector stage.
Physical frame rebind uses same original closed compact cost. -/
namespace Step17Source.Occupied.HardTwo
open Set Filter TopologicalSpace Metric
noncomputable section
variable {K X:Type*}
variable [TopologicalSpace K][CompactSpace K][T2Space K][MeasurableSpace K][BorelSpace K]
variable [MetricSpace X][CompactSpace X]
variable (A:K→Set X)(d:ℕ→X)

structure ActualOldCompactBorelStage432(n:ℕ) where
  idx:K→List ℕ
  len:∀k,(idx k).length=n
  hit:∀k,(A k∩actualOldClosedBallList432 d (idx k)).Nonempty
  fiber:∀l:List ℕ,MeasurableSet {k|idx k=l}

variable {A d}
def actualOldCompactBorelStageZero432(hA:∀k,(A k).Nonempty):
    ActualOldCompactBorelStage432 A d 0 where
  idx:=fun _=>[]
  len:=fun _=>rfl
  hit:=fun k=>by simpa [actualOldClosedBallList432] using hA k
  fiber:=fun l=>by
    by_cases h:l=[]
    · subst l; simp
    · have he:{k:K|([]:List ℕ)=l}=∅:=by
        ext k
        simp [Ne.symm h]
      rw [he]
      exact MeasurableSet.empty

theorem actualOldCompactBorelStageNextExists432(hd:DenseRange d){n:ℕ}
    (s:ActualOldCompactBorelStage432 A d n)(k:K):
    ∃j,(A k∩actualOldClosedBallList432 d (j::s.idx k)).Nonempty:=by
  obtain ⟨x,hx⟩:=s.hit k
  have hε:0<(1:ℝ)/((s.idx k).length+1):=by positivity
  obtain ⟨j,hj⟩:=denseRange_iff.mp hd x _ hε
  refine ⟨j,x,hx.1,?_⟩
  change x∈closedBall (d j) (1/(((s.idx k).length:ℝ)+1))∩actualOldClosedBallList432 d (s.idx k)
  exact ⟨Metric.mem_closedBall.mpr (le_of_lt (by simpa [dist_comm] using hj)),hx.2⟩

theorem actualOldCompactBorelStageEvent432(hc:IsClosed {(p:K×X)|p.2∈A p.1}){n:ℕ}
    (s:ActualOldCompactBorelStage432 A d n)(j:ℕ):
    MeasurableSet {k|(A k∩actualOldClosedBallList432 d (j::s.idx k)).Nonempty}:=by
  have he:{k|(A k∩actualOldClosedBallList432 d (j::s.idx k)).Nonempty}=
      ⋃l:List ℕ,{k|s.idx k=l}∩actualOldCompactGraphHit432 A d (j::l):=by
    ext k
    constructor
    · intro hk
      exact mem_iUnion.mpr ⟨s.idx k,rfl,hk⟩
    · intro hk
      obtain ⟨l,h₁,h₂⟩:=mem_iUnion.mp hk
      change s.idx k=l at h₁
      change (A k∩actualOldClosedBallList432 d (j::s.idx k)).Nonempty
      rw [h₁]
      exact h₂
  rw [he]
  exact MeasurableSet.iUnion (fun l=>(s.fiber l).inter
    (actualOldCompactGraphHitClosed432 A hc d (j::l)).measurableSet)

def actualOldCompactBorelStageNext432(hc:IsClosed {(p:K×X)|p.2∈A p.1})(hd:DenseRange d){n:ℕ}(s:ActualOldCompactBorelStage432 A d n):
    ActualOldCompactBorelStage432 A d (n+1):=by
  classical
  let j:K→ℕ:=fun k=>Nat.find (actualOldCompactBorelStageNextExists432 hd s k)
  have hm:Measurable j:=measurable_find (actualOldCompactBorelStageNextExists432 hd s)
    (actualOldCompactBorelStageEvent432 hc s)
  refine ⟨fun k=>j k::s.idx k,?_,?_,?_⟩
  · intro k
    simp [s.len]
  · intro k
    exact Nat.find_spec (actualOldCompactBorelStageNextExists432 hd s k)
  · intro l
    cases l with
    | nil => simp
    | cons a l =>
      have he:{k|j k::s.idx k=a::l}={k|j k=a}∩{k|s.idx k=l}:=by ext k;simp
      rw [he]
      exact (hm (measurableSet_singleton a)).inter (s.fiber l)

def actualOldCompactBorelStage432(hc:IsClosed {(p:K×X)|p.2∈A p.1})(hd:DenseRange d)(hA:∀k,(A k).Nonempty):∀n,ActualOldCompactBorelStage432 A d n
  | 0=>actualOldCompactBorelStageZero432 hA
  | n+1=>actualOldCompactBorelStageNext432 hc hd (actualOldCompactBorelStage432 hc hd hA n)

theorem actualOldCompactBorelStageNested432(hc:IsClosed {(p:K×X)|p.2∈A p.1})(hd:DenseRange d)(hA:∀k,(A k).Nonempty)(k:K)(n:ℕ):
    A k∩actualOldClosedBallList432 d ((actualOldCompactBorelStage432 hc hd hA (n+1)).idx k)⊆
      A k∩actualOldClosedBallList432 d ((actualOldCompactBorelStage432 hc hd hA n).idx k):=by
  intro x hx
  exact ⟨hx.1,hx.2.2⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactBorelStageEvent432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactBorelStageNested432


/-! Complete elementary compact graph Borel selector. The
physical original argmin instantiation remains the same literal
continuous cost; no independent measurable local gauge needed. -/
namespace Step17Source.Occupied.HardTwo
open Set Filter TopologicalSpace Metric
open scoped Topology
noncomputable section
variable {K X:Type*}
variable [TopologicalSpace K][CompactSpace K][T2Space K][MeasurableSpace K][BorelSpace K]
variable [MetricSpace X][CompactSpace X][MeasurableSpace X][BorelSpace X][Nonempty X][SeparableSpace X]

theorem actualOldCompactGraphBorelSelector432(A:K→Set X)
    (hc:IsClosed {(p:K×X)|p.2∈A p.1})(hA:∀k,(A k).Nonempty):
    ∃f:K→X,Measurable f∧∀k,f k∈A k:=by
  classical
  let d:=denseSeq X
  have hd:DenseRange d:=denseRange_denseSeq X
  let s:=actualOldCompactBorelStage432 hc hd hA
  let C:=fun (k:K)(n:ℕ)=>A k∩actualOldClosedBallList432 d ((s n).idx k)
  have hAc:∀k,IsClosed (A k):=by
    intro k
    exact hc.preimage (continuous_const.prodMk continuous_id)
  have hC:∀k n,IsClosed (C k n):=fun k n=>
    (hAc k).inter (actualOldClosedBallListClosed432 d _)
  have hN:∀k,(⋂n,C k n).Nonempty:=by
    intro k
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (C k)
    · exact actualOldCompactBorelStageNested432 hc hd hA k
    · exact fun n=>(s n).hit k
    · exact (hC k 0).isCompact
    · exact hC k
  let f:K→X:=fun k=>Classical.choose (hN k)
  have hf:∀k n,f k∈C k n:=fun k n=>mem_iInter.mp (Classical.choose_spec (hN k)) n
  let u:=fun n (k:K)=>d (((s (n+1)).idx k).headD 0)
  have hmu:∀n,Measurable (u n):=by
    intro n B hB
    have he:(u n)⁻¹' B=⋃l:List ℕ,{k|(s (n+1)).idx k=l}∩
        (if d (l.headD 0)∈B then univ else ∅):=by
      ext k
      constructor
      · intro hk
        refine mem_iUnion.mpr ⟨(s (n+1)).idx k,rfl,?_⟩
        have ht:d (((s (n+1)).idx k).headD 0)∈B:=hk
        rw [if_pos ht]
        exact mem_univ k
      · intro hk
        obtain ⟨l,hl,hv⟩:=mem_iUnion.mp hk
        by_cases ht:d (l.headD 0)∈B
        · change d (((s (n+1)).idx k).headD 0)∈B
          rwa [hl]
        · rw [if_neg ht] at hv
          exact hv.elim
    rw [he]
    apply MeasurableSet.iUnion
    intro l
    apply (s (n+1)).fiber l |>.inter
    split <;> simp
  have hdist:∀n k,dist (u n k) (f k)≤(1:ℝ)/((n:ℝ)+1):=by
    intro n k
    have hm:=hf k (n+1)
    have hlen:((s (n+1)).idx k).length=n+1:=(s (n+1)).len k
    cases he:(s (n+1)).idx k with
    | nil=>simp [he] at hlen
    | cons j l=>
      have hl:l.length=n:=by simp [he] at hlen;omega
      have hx:f k∈closedBall (d j) (1/((l.length:ℝ)+1)):=by
        change f k∈A k∩actualOldClosedBallList432 d ((s (n+1)).idx k) at hm
        rw [he] at hm
        exact hm.2.1
      rw [hl] at hx
      change dist (d (((s (n+1)).idx k).headD 0)) (f k)≤_
      rw [he]
      simpa [dist_comm] using hx
  have ht: Tendsto u atTop (𝓝 f):=by
    apply tendsto_pi_nhds.2
    intro k
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun n=>dist_nonneg) (fun n=>hdist n k) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨f,measurable_of_tendsto_metrizable hmu ht,fun k=>(hf k 0).1⟩

theorem actualOldContinuousCompactBorelArgmin432(F:K→X→ℝ)
    (hF:Continuous (fun p:K×X=>F p.1 p.2)):
    ∃f:K→X,Measurable f∧∀k y,F k (f k)≤F k y:=by
  exact actualOldCompactGraphBorelSelector432 (actualOldContinuousCompactArgmin432 F)
    (actualOldContinuousCompactArgminClosed432 F hF)
    (actualOldContinuousCompactArgminNonempty432 F hF)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldContinuousCompactBorelArgmin432
