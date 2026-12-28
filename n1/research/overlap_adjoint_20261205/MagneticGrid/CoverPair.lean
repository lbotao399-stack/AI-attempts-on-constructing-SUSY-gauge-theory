import ProbeMass

/-!
# The pair on the full covering space

Remove every lattice translate of the diagonal. The profiles can
wind round the torus. The reading is an actual integral on the two
unit cells, with both physical volume factors.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory Real Set
open XuGap.MagneticMixedDerivatives947 (MagCoord)

def periods : Set MagCoord := range (fun k : Fin 4 → ℤ => fun i => (k i:ℝ))

def offPeriods : Set (MagCoord × MagCoord) := {z | z.1 - z.2 ∉ periods}

theorem offPeriods_connected : IsConnected offPeriods := by
  have h : 1 < Module.rank ℝ MagCoord := by
    rw [← Module.finrank_eq_rank,Module.finrank_pi,Fintype.card_fin]
    norm_num
  have c : IsConnected periodsᶜ :=
    Set.Countable.isConnected_compl_of_one_lt_rank h (countable_range _)
  let f : MagCoord × MagCoord → MagCoord × MagCoord := fun z => (z.1+z.2,z.2)
  have e : offPeriods = f '' (periodsᶜ ×ˢ (univ : Set MagCoord)) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.1-z.2,z.2),⟨hz,mem_univ _⟩,by simp [f]⟩
    · rintro ⟨⟨x,y⟩,⟨hx,_⟩,rfl⟩
      change x+y-y ∉ periods
      rwa [add_sub_cancel_right]
  rw [e]
  exact (c.prod isConnected_univ).image f
    (((continuous_fst.add continuous_snd).prodMk continuous_snd).continuousOn)

def activePair (K : ℕ) : Set (MagCoord × MagCoord) :=
  closure (Icc (0:MagCoord) 1 ∩ Function.support (unitProbe K 0)) ×ˢ
  closure (Icc (0:MagCoord) 1 ∩ Function.support (unitProbe K π))

theorem active_compact (K : ℕ) : IsCompact (activePair K) :=
  (isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_left isClosed_Icc)).prod
  (isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_left isClosed_Icc))

theorem active_away (K : ℕ) : activePair K ⊆ offPeriods := by
  have h (r : ℝ) :
      closure (Icc (0:MagCoord) 1 ∩ Function.support (unitProbe K r)) ⊆
        {y : MagCoord | 1 ≤ 4 * cos (y 0 * K * (2*π) + r)} := by
    apply closure_minimal _ (isClosed_le continuous_const
      (continuous_const.mul (Real.continuous_cos.comp
        ((((continuous_apply 0).mul continuous_const).mul continuous_const).add continuous_const))))
    intro y hy
    change 1 ≤ 4 * cos (y 0 * K * (2*π) + r)
    by_contra! e
    exact hy.2 (smoothTransition.zero_of_nonpos (by linarith))
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨k,e⟩
  have a : 1 ≤ 4*cos (x 0*K*(2*π)+0) := h 0 hx
  have b : 1 ≤ 4*cos (y 0*K*(2*π)+π) := h π hy
  have e₀ : (k 0:ℝ) = x 0 - y 0 := congrFun e 0
  rw [add_zero,show x 0*K*(2*π) = y 0*K*(2*π)+(↑(k 0*(K:ℤ)):ℝ)*(2*π) by
    push_cast; rw [e₀]; ring, cos_add_int_mul_two_pi] at a
  rw [cos_add_pi] at b
  linarith

def fixedIntegral (S : MagneticScales) (K : ℕ) (k : MagCoord × MagCoord → ℂ) : ℂ :=
  ((S.period^8:ℝ):ℂ) * ∫ x in Icc (0:MagCoord) 1, (unitProbe K 0 x:ℂ) *
    ∫ y in Icc (0:MagCoord) 1, (unitProbe K π y:ℂ) * k (x,y)

theorem fixed_mass (S : MagneticScales) (K : ℕ) (k : MagCoord × MagCoord → ℂ)
    {b : ℂ} (constant : ∀ z ∈ activePair K, k z = b) :
    fixedIntegral S K k = b * (profiles S K:ℂ) := by
  have e : fixedIntegral S K k = fixedIntegral S K (fun _ => b) := by
    unfold fixedIntegral
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    by_cases a : unitProbe K 0 x = 0
    · simp [a]
    apply congrArg (fun w : ℂ => (unitProbe K 0 x:ℂ) * w)
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    by_cases c : unitProbe K π y = 0
    · simp [c]
    exact congrArg (fun t : ℂ => (unitProbe K π y:ℂ) * t) (constant (x,y) ⟨subset_closure ⟨hx,a⟩,subset_closure ⟨hy,c⟩⟩)
  rw [e]
  unfold fixedIntegral profiles total
  simp only [integral_mul_const,integral_complex_ofReal,Complex.ofReal_mul]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.offPeriods_connected
#print axioms XuGap.MagneticGrid.active_compact
#print axioms XuGap.MagneticGrid.active_away
#print axioms XuGap.MagneticGrid.fixed_mass
