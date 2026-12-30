import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Original Repair1 instruction record draw: a finite nonempty
actual component of independent uniform site priorities. Literal
finite product Lebesgue cube and minimum event, probability-integral
transform by the genuine component cardinal. -/
namespace XuGap.ActualRepairPriorityLaw851
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
abbrev Priorities (m:ℕ):=Fin (m+1)→ℝ

def priorityCube (m:ℕ):Set (Priorities m):=Icc (fun _=>0) (fun _=>1)
def above (m:ℕ)(t:ℝ):Set (Priorities m):=pi univ (fun _=>Ioc t 1)
def low (m:ℕ)(t:ℝ):Set (Priorities m):=priorityCube m\above m t
def cdf (m:ℕ)(t:ℝ):ℝ:=1-(1-t)^(m+1)

theorem cubeMass (m:ℕ):volume (priorityCube m)=1:=by
  unfold priorityCube
  rw [Real.volume_Icc_pi]
  simp

theorem aboveMass (m:ℕ)(t:ℝ):volume (above m t)=(ENNReal.ofReal (1-t))^(m+1):=by
  unfold above
  rw [Real.volume_pi_Ioc]
  simp

theorem actualLowEvent (m:ℕ)(t:ℝ)(σ:Priorities m)(hσ:σ∈priorityCube m):
    σ∈low m t↔∃i:Fin (m+1),σ i≤t:=by
  unfold low above
  rw [Set.mem_sdiff]
  refine ⟨fun h=>?_,fun h=>⟨hσ,?_⟩⟩
  · by_contra! hn
    apply h.2
    intro i _
    exact ⟨hn i,hσ.2 i⟩
  · intro hAbove
    obtain ⟨i,hi⟩:=h
    exact not_lt_of_ge hi ((hAbove i (Set.mem_univ _)).1)

theorem aboveSubset (m:ℕ)(t:ℝ)(ht:0≤t):above m t⊆priorityCube m:=by
  intro σ h
  constructor
  · intro i
    exact ht.trans (le_of_lt ((h i (Set.mem_univ _)).1))
  · intro i
    exact (h i (Set.mem_univ _)).2

theorem lowCDF (m:ℕ)(t:ℝ)(ht:0≤t)(ht1:t≤1):
    (volume (low m t)).toReal=cdf m t:=by
  have hm:MeasurableSet (above m t):=(measurableSet_pi Set.countable_univ).2 (Or.inl (fun _ _=>measurableSet_Ioc))
  have hfin:volume (above m t)≠∞:=by rw [aboveMass];exact ENNReal.pow_ne_top (by simp)
  unfold low cdf
  rw [measure_sdiff (aboveSubset m t ht) hm.nullMeasurableSet hfin,ENNReal.toReal_sub_of_le
      (measure_mono (aboveSubset m t ht)) (by rw [cubeMass];simp),cubeMass,aboveMass]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

theorem lowMonotone (m:ℕ)(s t:ℝ)(hst:s≤t):low m s⊆low m t:=by
  intro σ h
  refine ⟨h.1,?_⟩
  intro ha
  apply h.2
  intro i hi
  exact ⟨hst.trans_lt (ha i hi).1,(ha i hi).2⟩

theorem cdfStrict (m:ℕ){s t:ℝ}(_hs:0≤s)(ht:t≤1)(hst:s<t):
    cdf m s<cdf m t:=by
  unfold cdf
  have hle:0≤1-t:=by linarith
  have hlt:1-t<1-s:=by linarith
  have hp:=pow_lt_pow_left₀ hlt hle (Nat.succ_ne_zero m)
  exact sub_lt_sub_left hp 1

theorem actualQuantile (m:ℕ)(y:ℝ)(hy:0≤y)(hy1:y≤1):
    ∃t∈Icc (0:ℝ) 1,cdf m t=y:=by
  have hc:Continuous (cdf m):=by unfold cdf;fun_prop
  have h0:cdf m 0=0:=by simp [cdf]
  have h1:cdf m 1=1:=by simp [cdf]
  have h:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hc.continuousOn
  have hy':y∈Icc (cdf m 0) (cdf m 1):=by rw [h0,h1];exact ⟨hy,hy1⟩
  exact h hy'

theorem actualQuantileBin (m:ℕ)(s t:ℝ)(hs:0≤s)(hst:s≤t)(ht:t≤1):
    (volume (low m t\low m s)).toReal=cdf m t-cdf m s:=by
  have hms:MeasurableSet (low m s):=by
    unfold low priorityCube above
    exact measurableSet_Icc.diff ((measurableSet_pi Set.countable_univ).2 (Or.inl (fun _ _=>measurableSet_Ioc)))
  have hf (a:ℝ):volume (low m a)≠∞:=by
    apply ne_of_lt
    calc
      _≤volume (priorityCube m):=measure_mono Set.sdiff_subset
      _=1:=cubeMass m
      _<∞:=by simp
  rw [measure_sdiff (lowMonotone m s t hst) hms.nullMeasurableSet (hf s),
    ENNReal.toReal_sub_of_le (measure_mono (lowMonotone m s t hst)) (hf t),
    lowCDF m t (hs.trans hst) ht,lowCDF m s hs (hst.trans ht)]

def minPriority (m:ℕ)(σ:Priorities m):ℝ:=
  Finset.univ.inf' Finset.univ_nonempty σ

theorem minPriorityRead (m:ℕ)(σ:Priorities m)(t:ℝ):
    minPriority m σ≤t↔∃i:Fin (m+1),σ i≤t:=by
  unfold minPriority
  simp

theorem minPriorityInCube (m:ℕ)(σ:Priorities m)(hσ:σ∈priorityCube m):
    minPriority m σ∈Icc (0:ℝ) 1:=by
  constructor
  · unfold minPriority
    exact Finset.le_inf' _ _ (fun i _=>hσ.1 i)
  · exact (minPriorityRead m σ 1).mpr ⟨0,hσ.2 0⟩

theorem actualUniformCDF (m:ℕ)(y:ℝ)(hy:0≤y)(hy1:y≤1):
    (volume {σ:Priorities m | σ∈priorityCube m ∧ cdf m (minPriority m σ)≤y}).toReal=y:=by
  obtain ⟨t,ht,hey⟩:=actualQuantile m y hy hy1
  have he:{σ:Priorities m | σ∈priorityCube m ∧ cdf m (minPriority m σ)≤y}=low m t:=by
    ext σ
    constructor
    · rintro ⟨hσ,hm⟩
      have hmI:=minPriorityInCube m σ hσ
      have hmt:minPriority m σ≤t:=by
        by_contra! h
        have hh:=cdfStrict m ht.1 hmI.2 h
        rw [hey] at hh
        exact (not_lt_of_ge hm) hh
      exact (actualLowEvent m t σ hσ).mpr ((minPriorityRead m σ t).mp hmt)
    · intro h
      have hσ:σ∈priorityCube m:=h.1
      have hm: minPriority m σ≤t:=(minPriorityRead m σ t).mpr ((actualLowEvent m t σ hσ).mp h)
      have hmI:=minPriorityInCube m σ hσ
      refine ⟨hσ,?_⟩
      rw [←hey]
      rcases lt_or_eq_of_le hm with hlt|heq
      · exact le_of_lt (cdfStrict m hmI.1 ht.2 hlt)
      · rw [heq]
  rw [he,lowCDF m t ht.1 ht.2,hey]

end
end XuGap.ActualRepairPriorityLaw851
#print axioms XuGap.ActualRepairPriorityLaw851.cubeMass
#print axioms XuGap.ActualRepairPriorityLaw851.actualLowEvent
#print axioms XuGap.ActualRepairPriorityLaw851.lowCDF
#print axioms XuGap.ActualRepairPriorityLaw851.cdfStrict
#print axioms XuGap.ActualRepairPriorityLaw851.actualQuantile
#print axioms XuGap.ActualRepairPriorityLaw851.actualQuantileBin

#print axioms XuGap.ActualRepairPriorityLaw851.actualUniformCDF
