import ChargeLimit.EuclideanScaling
import ChargeLimit.LogConstruction
import ChargeLimit.ReflectedMean

/-! Step 22, the two even observables. These are readings of the
original signed *ordered Euclidean limit table*. Neither analytic
continuation nor boundary extraction enters either estimate. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered
open Physical Tubes GNS

def pairAt (D : Data) (g : Test) (b r : ℝ) : ℂ :=
  (weightLog b r:ℂ) * D.euclideanPair (dilate r (reflect g)) (dilate r g)

def squareAt (D : Data) (g : Test) (b r t : ℝ) : ℂ :=
  ((weightLog b r)^2:ℝ) * D.reflectedSquare t (dilate r (reflect g)) (dilate r g)

/-- For each tolerance one may choose the placement of the reflected
pair anew. A fixed T followed by the limit r → 0 also suffices. -/
def EuclideanEstimates (D : Data) (g : Test) (b : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (c : ℂ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝[>] 0) ∧ c ≠ 0 ∧
    Tendsto (fun n => pairAt D g b (r n)) atTop (𝓝 c) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ t : ℝ, Gap t (dilate (r n) (reflect g)) ∧
      (squareAt D g b (r n) t).re ≤ ‖c‖^2 + ε

variable {D : Data} {g : Test} {b r t : ℝ}

lemma scaled_order (h : Before g) (hr : 0 < r) :
    PairOrder (dilate r (reflect g)) (dilate r g) := by
  rw [← reflect_dilate hr]
  exact (h.dilation hr).ordered

lemma WightmanData.pair_eq (p : WightmanData D) (h : Before g) (hr : 0 < r) :
    pairAt D g b r = samplePair D.moment h.boundaryTest b r := by
  rw [pairAt,p.euclidean_diagonal h hr,samplePair]

lemma WightmanData.pair_le (p : WightmanData D) (h : Before g) (hr : 0 < r)
    (ht : Gap t (dilate r (reflect g))) :
    ‖pairAt D g b r‖ ^ 2 ≤ (squareAt D g b r t).re := by
  rw [pairAt,squareAt,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (p.reflection_bound (scaled_order h hr) ht) (sq_nonneg _)

variable {S : Type} [MeasurableSpace S] {P : Measure S} {E : S → Data} {L : Regulators}

lemma SignedLimits.mean_read (hs : SignedLimits L P E) {k : ℕ} (l : Fin k → Paper.Field)
    (f : SchwartzMap (Points k) ℂ) (hf : TimeOrdered f) :
    MeanValue P (fun s => (E s).get l f) (L.table.get l f) :=
  ⟨(hs.limits l f hf).1,(hs.limits l f hf).2.limUnder_eq.symm⟩

theorem SignedLimits.estimate_sample (hs : SignedLimits L P E)
    (hw : ∀ᵐ s ∂P, WightmanData (E s)) (h : Before g) (he : EuclideanEstimates L.table g b) :
    ∀ᵐ s ∂P, LogSample (E s).moment h.boundaryTest b := by
  haveI := hs.probability
  obtain ⟨r,c,hp,hr,hc,ha,hq⟩ := he
  have hu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      SmallMean P (fun s => pairAt (E s) g b (r n) - c) ε := by
    filter_upwards [hq _ (half_pos hε),mean_slack ha hε] with n hn hy
    obtain ⟨t,ht,he⟩ := hn
    have ho := scaled_order h (hp n)
    have h₂ : MeanValue P (fun s => pairAt (E s) g b (r n)) (pairAt L.table g b (r n)) :=
      (hs.mean_read pairLabels _ ho.ordered2).scale _
    have h₄ : MeanValue P (fun s => squareAt (E s) g b (r n) t) (squareAt L.table g b (r n) t) :=
      (hs.mean_read squareLabels _ (ho.ordered4 ht)).scale _
    exact reflected_mean c h₂ h₄ (hw.mono fun _ p => p.pair_le h (hp n) ht) (hy _ he)
  obtain ⟨φ,hφ,hv⟩ := common_scale (x:=fun n s => pairAt (E s) g b (r n)) hu
  filter_upwards [hw,hv] with s ps hlim
  exact ⟨r ∘ φ,c,hr.comp hφ.tendsto_atTop,hc,hlim.congr fun n => ps.pair_eq h (hp _)⟩

end ChargeLimit.Ordered
