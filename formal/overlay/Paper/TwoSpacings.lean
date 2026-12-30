import Paper.Step07
import Paper.Fluctuation
import Paper.GaugeIntegral
import Paper.PositiveCutoff
import Paper.Spacing

/-! # The two quadratic factors on one Wilson background

The gauge field has side 2N, the gluino side N. The cell widths d and b
can be chosen separately. Use d=b for equal block ratios and d=2b for equal
physical cell widths. The conclusion concerns the forms of Step 7 only. -/

namespace Paper.Wilson
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {β : ℝ} {η : SU2 → ℝ}

private lemma flat {r : ℝ} (hr : 0 ≤ r) {U : GaugeField N}
    (h : ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ r) :
    ∀ x i j, ‖(plaquette U x i j).val-1‖ ≤ r := by
  intro x i j
  by_cases n : i=j
  · subst j
    simpa [plaquette] using hr
  · exact h x i j n

/-- The gauge and gluino bounds apply on the same closed support. The gluino
logarithm is controlled directly in terms of the original fine links. -/
theorem quadratic {d b : ℕ} (hd : 0<d) (hb : 0<b) :
    ∃ δ c C r : ℝ, 0<δ ∧ 0<c ∧ 0<C ∧ 0<r ∧ r<1 ∧
    ∀ η : SU2 → ℝ, IsCutoff η → (∀ g, η g ≠ 0 → ‖g.val-1‖ ≤ δ) →
    ∀ (N : ℕ+), d ∣ (N*2 : ℕ+).val → b ∣ N.val → ∀ (β : ℝ) (cut : Lattice N),
      let S : Set (GaugeField (N*2)) := tsupport (wilsonWeight β η)
      Controlled S (gaugeForm d) c C r ∧
      Controlled (fermionLinks '' S) (gluinoForm b cut) c C r ∧
      ∃ u : GaugeField (N*2) → Lattice (N*2) → ℝ, ∃ v : GaugeField (N*2) → Lattice N → ℝ,
      (∀ U ∈ S,
        Integrable (fun A => Real.exp (-gaugeEnergy d U A/2)) ∧
        (∫ A, Real.exp (-gaugeEnergy d U A/2)) =
          Real.sqrt (2*Real.pi)^Fintype.card (Lattice (N*2) × Fin 4 × Fin 3) * Real.exp (∑ x, u U x) ∧
        berezin (gaussian (onSpin chargeConj*gluinoForm b cut (fermionLinks U)))/massIntegral N =
          (Real.exp (∑ x, v U x) : ℂ)) ∧
      (∀ U ∈ S, (∀ y, ‖u U y‖ ≤ C/2) ∧ ∀ x, ‖v U x‖ ≤ C/2) ∧
      ∀ U ∈ S, ∀ V ∈ S, ∀ R,
        (∀ y, AgreeNear y R U V → ‖u U y-u V y‖ ≤ C/2*r^R) ∧
        ∀ x, AgreeNear (fineSite x) (2*R+1) U V → ‖v U x-v V x‖ ≤ C/2*r^R := by
  obtain ⟨ε,c,C,r,e0,c0,C0,r0,r1,H⟩ := (step07 hd).2.2
  obtain ⟨ζ,a,A,t,f0,a0,A0,t0,t1,F⟩ := (step07 hb).2.2
  refine ⟨min ε (ζ/4),min c a,max C A,max r t,by positivity,lt_min c0 a0,
    lt_max_of_lt_left C0,lt_max_of_lt_left r0,max_lt r1 t1,fun η hη small N hdN hbN β cut => ?_⟩
  intro S
  have s (U) (hU : U ∈ S) := support_below (β:=β) small hU
  have g : Controlled S (gaugeForm d) (min c a) (max C A) (max r t) := by
    refine ((H _ hdN).1).mono ?_ (min_le_left _ _) (le_max_left _ _) C0.le r0.le (le_max_left _ _)
    exact fun U hU => flat e0.le (fun x i j n => (s U hU x i j n).trans (min_le_left _ _))
  have f : Controlled (fermionLinks '' S) (gluinoForm b cut) (min c a) (max C A) (max r t) := by
    refine ((F N hbN).2 cut).mono ?_ (min_le_right _ _) (le_max_right _ _) A0.le t0.le (le_max_right _ _)
    rintro _ ⟨U,hU,rfl⟩
    refine flat f0.le fun x i j n => ?_
    have k := loop_size U (fun y l m u => (s U hU y l m u).trans (min_le_right _ (ζ/4))) x n
    change size _ ≤ ζ
    exact k.trans (by linarith)
  have reg : ∀ W ∈ fermionLinks '' S, Regular W := by
    rintro _ ⟨U,hU,rfl⟩ x i j n
    exact (support_plaquettes hη hU x i j n).trans (by norm_num)
  obtain ⟨u,gu,su,du⟩ := Gaussian.gauge d (lt_min c0 a0) g
  obtain ⟨v,fv,sv,dv⟩ := Majorana.local_log b cut (lt_min c0 a0) reg f
  have mem (U) (h : U ∈ S) : fermionLinks U ∈ fermionLinks '' S := ⟨U,h,rfl⟩
  exact ⟨g,f,u,fun U => v (fermionLinks U),
    fun U h => ⟨(gu U h).1,(gu U h).2,fv _ (mem U h)⟩,
    fun U h => ⟨su U h,sv _ (mem U h)⟩,
    fun U h V k R => ⟨fun y => du U h V k y R,fun x e => dv _ (mem U h) _ (mem V k) x R e.fermion⟩⟩

end
end Paper.Wilson
