import GaugeFieldConstruction.Hall
/-!
# Multiplicity of the gauge current on the adjoint

An equivariant map from the Lie algebra to matrices on the adjoint is a multiple of the
representation itself.
--@upstream 4 10
lemma lie_torus_raise : lie torus raise = (2:ℂ) • raise := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [lie,torus,raise,Matrix.mul_apply,Fin.sum_univ_succ]
  norm_num
lemma lie_raise_raise : lie raise raise = 0 := Subtype.ext (sub_self _)
lemma lie_raise_lower : lie raise lower = torus := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [lie,torus,raise,lower,Matrix.mul_apply,Fin.sum_univ_succ]
lemma lie_lower_raise : lie lower raise = -torus := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [lie,torus,raise,lower,Matrix.mul_apply,Fin.sum_univ_succ]
lemma lie_lower_torus : lie lower torus = (2:ℂ) • lower := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [lie,torus,lower,Matrix.mul_apply,Fin.sum_univ_succ]
  norm_num
lemma sl_span (y : sl) : y = y.val 0 1 • raise + y.val 1 0 • lower + y.val 0 0 • torus := by
  have p : y.val 0 0 + y.val 1 1 = 0 := by have := y.property; rwa [payable, Matrix.trace_fin_two] at this
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [raise,lower,torus]
  linear_combination p

/-- An equivariant map that vanishes on the raising element vanishes. -/
lemma leader (A : sl →ₗ[ℂ] U) (p : Wcov A) (k : A raise = 0) : A = 0 := by
  have t : A torus = 0 := by
    rw [← neg_eq_zero, ← map_neg, ← lie_lower_raise, p, k]; simp
  have l : A lower = 0 := by
    have h : (2:ℂ) • A lower = 0 := by rw [← map_smul, ← lie_lower_torus, p, t]; simp
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  ext1 y; rw [sl_span y]; simp [k,t,l]

/-- On the raising element an equivariant map is a multiple of the representation. -/
lemma top (A : sl →ₗ[ℂ] U) (p : Wcov A) : ∃ a : ℂ, A raise = a • repX raise.val := by
  let w : Sheet → ℂ := ![2,0,-2]
  have hw : repX torus.val = diagonal w := by
    rw [rep_torus]; ext i j; fin_cases i <;> fin_cases j <;> simp [w]
  have h (i j) : (2-(w i-w j))*A raise i j = 0 := by
    have := Matrix.ext_iff.mpr (p torus raise) i j
    rw [lie_torus_raise, map_smul, hw, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, smul_eq_mul] at this
    linear_combination this
  have z (i j) (k : 2-(w i-w j) ≠ 0) : A raise i j = 0 := (mul_eq_zero.mp (h i j)).resolve_left k
  have e := Matrix.ext_iff.mpr (p raise raise) 0 2
  rw [lie_raise_raise, map_zero, rep_raise] at e
  simp [-Matrix.cons_mul, Matrix.mul_apply, Fin.sum_univ_succ] at e
  have n := rt_ne
  refine ⟨A raise 0 1/SU.rt, ?_⟩
  have e' : A raise 1 2 = A raise 0 1 := mul_right_cancel₀ n (by linear_combination -e)
  rw [rep_raise]
  have g (i j) (q : ¬(i=0∧j=1)) (q' : ¬(i=1∧j=2)) : A raise i j = 0 := by
    refine z i j ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd ⟨rfl,rfl⟩ q
      | exact absurd ⟨rfl,rfl⟩ q'
      | norm_num [w]
  ext i j; fin_cases i <;> fin_cases j <;> first
    | (simp [n]; done)
    | (simp [n]; exact e')
    | (rw [show (_ : ℂ) = 0 from g _ _ (by decide) (by decide)]; simp)

def two (a : ℂ) : U := a • 1

def coat (a : ℂ) : sl →ₗ[ℂ] U where
  toFun u := two a*repX u.val
  map_add' _ _ := by rw [Submodule.coe_add,rep_add,mul_add]
  map_smul' _ _:= by rw [Submodule.coe_smul,rep_s]; simp
/-- Couplings are complexified but on physical colors. -/
def tint (a : ℂ) : C →ₗ[ℝ] U where
  toFun u:=coat a (core u)
  map_add' u v:=by rw [(hues u v 0).1,map_add]
  map_smul' r c:=by rw [(hues c c r).2,map_smul]; simp [Complex.coe_smul]
lemma tints (a : ℂ) : action (tint a) := by
  intro u x; change blockRep u*(two a*repX (H x))= _
  change _=two a*repX (H (_))*blockRep u
  rw [← mul_assoc,(pure_singular (two a)).mpr ⟨a,rfl⟩ u,mul_assoc,direction,mul_assoc]
lemma risen (a : ℂ) : extend (tint a)=coat a := detects (fun i=> base _ _)

theorem tinted (V : C →ₗ[ℝ] U) : action V ↔ ∃ a,V=tint a := by
  constructor; swap
  · rintro ⟨a,rfl⟩; exact tints _
  intro h
  have w : Wcov (extend V) := earned V h
  obtain ⟨a,e⟩ := top _ w
  have h' : Wcov (coat a) := by rw [←risen]; exact earned _ (tints a)
  have d : Wcov (extend V-coat a) := fun z y=>by
    simp only [LinearMap.sub_apply,w z y,h' z y,mul_sub,sub_mul]; abel
  have v : extend V=coat a := sub_eq_zero.mp <| leader _ d <| by
    rw [LinearMap.sub_apply,e]; change _ - two a*repX raise.val=0; simp [two]
  refine ⟨a,?_⟩; ext1 i; rw [← base V,v]; rfl
theorem tint_faith {a c : ℂ} (h : tint a=tint c) : a=c := by
  have hp : coat a=coat c := by rw [←risen,←risen,h]
  have e := Matrix.ext_iff.mpr (congr_arg (fun i : sl→ₗ[ℂ] U => i raise) hp) 0 1
  change (two a*repX raise.val) 0 1=(two c*repX raise.val) 0 1 at e
  rw [rep_raise] at e; simpa [two,rt_ne] using e
end YM.GaugeFieldConstruction.Matter
