import D4Bridge.PairFunctions

/-! Products of arbitrary entries are spanned by matrix coefficients of paired symmetric powers. The two column choices are independent. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
theorem column_pair_mem (B : SpinKinematics Z.action) (v : V) (u d : WeylPair)
    (i j k l : ℕ) :
    (fun g => ((columnEntry B 0 u ^ i * columnEntry B 1 u ^ j) g *
      conj ((columnEntry B 0 d ^ k * columnEntry B 1 d ^ l) g)) • v) ∈
      pairHull B (rightSpin Λ V) := by
  let ij : Fin (i+j+1) := ⟨j,by omega⟩
  let kl : Fin (k+l+1) := ⟨l,by omega⟩
  apply pair_subset (pair_coefficient B v (ij,kl))
  refine ⟨spinPairPower (i+j) (k+l) u (conj d), ?_⟩
  funext g
  rw [column_conj_slot]
  simp only [pairCoefficient,LinearMap.coe_mk,AddHom.coe_mk,pair_transform,
    column_slot,spinPairPower]
  rfl

theorem column_pair_span (B : SpinKinematics Z.action) (v : V)
    {f r : Λ → ℂ} (hf : f ∈ columnSpan B) (hr : r ∈ columnSpan B) :
    (fun g => (f g * conj (r g)) • v) ∈ pairHull B (rightSpin Λ V) := by
  unfold columnSpan at hf hr
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,i,j⟩,rfl⟩ := hx
    induction hr using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨d,k,l⟩,rfl⟩ := hy
      exact column_pair_mem B v u d i j k l
    | zero => simp; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy =>
      simpa only [Pi.add_apply,Pi.add_def,map_add,mul_add,add_smul] using
        (pairHull B (rightSpin Λ V)).add_mem hx hy
    | smul a _ _ hx =>
      simp only [mul_smul] at hx
      simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm _ (conj a),mul_smul]
      exact (pairHull B (rightSpin Λ V)).smul_mem (conj a) hx
  | zero => simp; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy =>
    simpa only [Pi.add_apply,Pi.add_def,add_mul,add_smul] using
      (pairHull B (rightSpin Λ V)).add_mem hx hy
  | smul a _ _ hx =>
    simp only [mul_smul] at hx
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_smul]
    exact (pairHull B (rightSpin Λ V)).smul_mem a hx

theorem word_mem_hull (B : SpinKinematics Z.action) (v : V) (w : List SpinEntry) :
    (fun g => spinMonomial (B.matrix g) w • v) ∈ pairHull B (rightSpin Λ V) := by
  obtain ⟨f,hf,r,hr,e⟩ := word_columns B w
  simp only [e]
  exact column_pair_span B v hf hr

theorem orbit_mem_hull {v : V} {k : ℕ} {w : Fin k → List SpinEntry} {u : Fin k → V}
    (h : ∀ g, A g v = ∑ i, spinMonomial (B.matrix g) (w i) • u i) :
    spinOrbitMap A v ∈ pairHull B (rightSpin Λ V) := by
  have e : spinOrbitMap A v = ∑ i, fun g => spinMonomial (B.matrix g) (w i) • u i := by
    funext g
    rw [Finset.sum_apply]
    exact h g
  rw [e]
  exact Submodule.sum_mem _ fun i _ => word_mem_hull B (u i) (w i)

#print axioms XuGap.NativeSchwartz.column_pair_mem
#print axioms XuGap.NativeSchwartz.column_pair_span
#print axioms XuGap.NativeSchwartz.word_mem_hull
#print axioms XuGap.NativeSchwartz.orbit_mem_hull
end XuGap.NativeSchwartz
