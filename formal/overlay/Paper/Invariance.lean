import Paper.Theory
import Paper.Charge

/-! # The rotation of the chiral components by `i` and `-i` -/
namespace Paper
open Matrix Complex MeasureTheory Module
noncomputable section
variable {N : ℕ+}

/-- The chirality of a gluino component: `1` for the upper two spin components and `-1` for the lower two. -/
def chirality (p : Component N) : ℤ := if p.2.1.val < 2 then 1 else -1
/-- The phase of a component under the rotation `exp (iπγ₅/2)`. -/
def quarter (p : Component N) : ℂ := I^chirality p
lemma five_diagonal : (onSpin (N:=N) gammaFive)=diagonal fun p => ((chirality p : ℤ) : ℂ) := by
  ext ⟨x,s,a⟩ ⟨y,u,b⟩
  by_cases h : x=y
  · subst h
    fin_cases s <;> fin_cases u <;> by_cases k : a=b <;> simp [onSpin,gammaFive,chirality,Matrix.one_apply,k]
  · simp [onSpin,h]
lemma site_quarter : (siteRotation (Real.pi/2) : FieldOp N)=diagonal quarter := by
  unfold siteRotation
  rw [five_diagonal,← diagonal_smul]
  refine (Matrix.exp_diagonal _).trans (congrArg _ ?_)
  funext p
  refine (Pi.coe_exp _ p).trans ?_
  simp only [Pi.smul_apply,smul_eq_mul,quarter]
  rw [← Complex.exp_eq_exp_ℂ]
  have e : Complex.exp (I*(Real.pi/2))=I := by rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
  push_cast
  rw [mul_comm,Complex.exp_int_mul,e]
/-- A theory is invariant if its gluino integral has the symmetry at almost every gauge field. -/
def Theory.Chiral (T : Theory N) : Prop := ∀ᵐ U ∂T.measure, ∀ A, T.gluino U (subst (diagonal quarter) A)=T.gluino U A
lemma quarter_block (U : GaugeField (N*3*2)) : (diagonal quarter : FieldOp N)*blockGluino U=blockGluino U*(diagonal quarter : FieldOp (N*3)) := by
  ext p q
  have h : (diagonal quarter * blockGluino U : Matrix (Component N) (Component (N*3)) ℂ) p q=quarter p*blockGluino U p q := diagonal_mul ..
  have k : (blockGluino U * diagonal quarter : Matrix (Component N) (Component (N*3)) ℂ) p q=blockGluino U p q*quarter q := mul_diagonal ..
  refine h.trans (Eq.trans ?_ k.symm)
  simp only [blockGluino,of_apply,Matrix.one_apply,quarter,chirality]
  by_cases e : p.2.1=q.2.1
  · rw [e]; ring
  · simp [e]
theorem block_chiral (T : Theory (N*3)) (h : T.Chiral) : T.block.Chiral := by
  haveI := T.block.finite
  have key : ∀ A, ∀ᵐ V ∂T.block.measure, T.block.gluino V (subst (diagonal quarter) A)=T.block.gluino V A := by
    intro A
    have i := (T.block.integrable (subst (diagonal quarter) A)).sub (T.block.integrable A)
    have z : (fun V => T.block.gluino V (subst (diagonal quarter) A)-T.block.gluino V A)=ᵐ[T.block.measure] 0 := by
      refine i.ae_eq_zero_of_forall_setIntegral_eq_zero fun s ms _ => ?_
      classical
      have tame : ∀ B : Grassmann N, Tame (fun V : GaugeField (N*2) => s.indicator (fun _ => (1:ℂ)) V • B) := fun B =>
        Tame.smul (measurable_const.indicator ms) ⟨1,fun V => by by_cases k : V ∈ s <;> simp [k]⟩ (tame_const B)
      have v : ∀ B : Grassmann N, ∫ V in s, T.block.gluino V B ∂T.block.measure=
          T.value (blockObservable fun V => s.indicator (fun _ => (1:ℂ)) V • B) := by
        intro B
        rw [← block_value T (tame B),← integral_indicator ms]
        refine integral_congr_ae (ae_of_all _ fun V => ?_)
        dsimp only
        by_cases k : V ∈ s <;> simp [k]
      change ∫ V in s, (T.block.gluino V (subst (diagonal quarter) A)-T.block.gluino V A) ∂_=0
      rw [integral_sub (T.block.integrable _).integrableOn (T.block.integrable _).integrableOn,v,v,sub_eq_zero]
      refine integral_congr_ae ?_
      filter_upwards [h] with U hU
      unfold blockObservable
      simp only [map_smul]
      have c : subst (blockGluino U) (subst (diagonal quarter) A)=subst (diagonal quarter) (subst (blockGluino U) A) :=
        (subst_comp _ _ _).trans ((congrArg (fun R => subst R A) (quarter_block U)).trans (subst_comp _ _ _).symm)
      rw [c,hU]
    filter_upwards [z] with V hV using sub_eq_zero.mp hV
  have all : ∀ᵐ V ∂T.block.measure, ∀ i, T.block.gluino V (subst (diagonal quarter) (finBasis ℂ (Grassmann N) i))=T.block.gluino V (finBasis ℂ _ i) :=
    ae_all_iff.mpr fun i => key _
  filter_upwards [all] with V hV A
  have : T.block.gluino V ∘ₗ (subst (diagonal quarter)).toLinearMap=T.block.gluino V := (finBasis ℂ (Grassmann N)).ext hV
  exact LinearMap.congr_fun this A
theorem blocks_chiral : ∀ k (T : Theory (fine N k)), T.Chiral → (T.blocks k).Chiral
  | 0,_,h => h
  | k+1,T,h => blocks_chiral k T.block (block_chiral T h)
/-- The lattice theory is invariant if the index is a multiple of four on the support of the weight. -/
theorem original_chiral (cut : Lattice N) (w : Weight N) (h : ∀ U, w.density U ≠ 0 → ∃ k : ℤ, latticeIndex cut (fermionLinks U)=4*k) :
    (original cut w).Chiral := by
  refine ae_of_all _ fun U A => ?_
  change ((w.density U:ℂ) • fiber cut (fermionLinks U)) _=((w.density U:ℂ) • fiber cut (fermionLinks U)) A
  by_cases z : w.density U=0
  · simp [z]
  obtain ⟨k,hk⟩ := h U z
  have r := fiber_rotation cut (fermionLinks U) (w.regular U z) (Real.pi/2) A
  rw [site_quarter,hk] at r
  rw [LinearMap.smul_apply,LinearMap.smul_apply,r]
  have e : Complex.exp (I*((Real.pi/2:ℝ):ℂ)*(4*k))=1 := by
    rw [show I*((Real.pi/2:ℝ):ℂ)*(4*k)=k*(2*Real.pi*I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [e,one_mul]
end
end Paper
