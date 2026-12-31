import ChargeLimit.CenterMean

/-! A raw version of the two short-distance tests. Only a fixed
smeared bilinear pair, its translates and their adjoints occur.
No limiting free fields or choice of a continuum density is used. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace ChargeLimit.Ordered
open Physical GNS

def rawPair (f : Test) (b r : ℝ) : Formal :=
  (weightLog b r:ℂ) • ket (pairWord (dilate r f))

def rawFour (m : Word → ℂ) (f : Test) (b r : ℝ) (a : X) : ℝ :=
  overlap m (rawPair f b r) 0 a

lemma rawPair_read (m : Word → ℂ) (f : Test) (b r : ℝ) :
    GNS.coefficient m (rawPair f b r) = samplePair m f b r := by
  rw [rawPair,← GNS.single_eq]
  simp [GNS.coefficient,GNS.gram,ket,entry,samplePair]

lemma rawFour_read (m : Word → ℂ) (f : Test) (b r : ℝ) (a : X) :
    rawFour m f b r a =
      (weightLog b r)^2 * (entry m (pairWord (dilate r f))
        (shiftWord a (pairWord (dilate r f)))).re := by
  rw [rawFour,GNS.overlap,motion_one,rawPair,map_smul,motion_shift,← GNS.single_eq,← GNS.single_eq]
  simp [GNS.gram,pow_two]

def PairEstimates (D : Data) (f : Test) (b : ℝ) : Prop :=
  ∃ (ρ : ℕ → ℝ) (a : ℕ → X) (c : ℂ) (K : ℕ → ℝ),
    (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝[>] 0) ∧ c ≠ 0 ∧
    Tendsto (fun n => samplePair D.compactNumber f b (ρ n)) atTop (𝓝 c) ∧
    (∀ d : ℕ, Tendsto (fun n => rawFour D.compactNumber f b (ρ n) (d • a n)) atTop (𝓝 (K d))) ∧
    Tendsto K atTop (𝓝 (‖c‖^2))

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {M : S → Word → ℂ} {D : Data} {f : Test} {b : ℝ}

theorem PairEstimates.cluster (h : PairEstimates D f b)
    (hs : ∀ᵐ s ∂P, InvariantState (M s))
    (hm : MeanAt P M D.compactNumber 4) (hf : HasCompactSupport (⇑f)) : PairCluster D f b := by
  obtain ⟨ρ,a,c,K,hp,hr,hc,ht,hu,hk⟩ := h
  refine ⟨ρ,a,c,hp,hr,hc,Separates.of_limit (L:=fun d => K d - ‖c‖^2) ?_ ?_⟩
  · intro d
    have hq : Tendsto (fun n => (conj c * samplePair D.compactNumber f b (ρ n)).re)
        atTop (𝓝 (‖c‖^2)) := by
      have hb := (Complex.continuous_re.tendsto _).comp (ht.const_mul (conj c))
      rwa [mul_comm (conj c),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hb
    have hv := ((hu d).sub (hq.const_mul 2)).add_const (‖c‖^2)
    rw [show K d - 2 * ‖c‖^2 + ‖c‖^2 = K d - ‖c‖^2 by ring] at hv
    refine hv.congr' (Eventually.of_forall fun n => ?_)
    have hw : rawPair f b (ρ n) ∈ compactSums ⊓ short 2 :=
      Submodule.smul_mem _ _ ⟨compact_ket (pair_compact (dilate_compact (hp n) hf)),
        short_ket le_rfl⟩
    rw [rawFour,← rawPair_read,← hm.subtract_overlap hs hw c (d • a n)]
    rfl
  · have hv := hk.sub_const (‖c‖^2)
    rw [sub_self] at hv
    exact hv

end ChargeLimit.Ordered
