import Paper.PairFlip
import Paper.Fluctuation

/-! # Nonnegativity of the Pfaffian with selected subtractions

The new grading and the new pairing both include the reflection.
Their product is unchanged. This works at zero modes and for a set
containing an arbitrary mix of chiralities. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

theorem ratio (e : ι × Bool ≃ n) (s : Finset ι) (C G D : Matrix n n ℂ)
    (c : C=pairing e) (g : G*G=1) (a : IsSelfAdjoint G) (b : Gᵀ=G)
    (k : G*C=C*G) (h : IsSelfAdjoint (G*D)) (u : Dᵀ*C=C*D)
    (j : (C*G).map star=C*G) (p : (C*G)*(C*G)ᵀ=1)
    (r : G*reflect e s=reflect e s*G)
    (d : ∃ V : Matrix n n ℂ, star V*V=1 ∧ D=(1/2:ℝ) • (1+V)) :
    0 ≤ pfaffian e (C*(D-mask e s))/pfaffian e (C*reflect e s) := by
  let R := reflect e s
  let P := mask e s
  have rr : R*R=1 := involution e s
  have rt : Rᵀ=R := symmetric e s
  have rs : star R=R := hermitian e s
  have rc : R*C=C*R := by rw [c]; exact preserves e s
  have rg : R*G=G*R := r.symm
  have ep : P=(1/2:ℝ) • ((1:Matrix n n ℂ)-R) := mask_eq e s
  have tp : Pᵀ=P := by rw [ep,transpose_smul,transpose_sub,transpose_one,rt]
  have cp : P*C=C*P := by
    rw [ep,smul_mul_assoc,sub_mul,one_mul,mul_smul_comm,mul_sub,mul_one,rc]
  have cg : (C*R)*(R*G)=C*G := by rw [← mul_assoc,mul_assoc C,rr,mul_one]
  have hG : IsSelfAdjoint (R*G) := by rw [IsSelfAdjoint,star_mul,rs,a,r]
  have hP : IsSelfAdjoint (G*P) := by
    rw [ep,mul_smul_comm,mul_sub,mul_one,r]
    exact (by rw [IsSelfAdjoint,star_smul,star_trivial,star_sub,a,hG])
  have cn : pfaffian e (C*R) ≠ 0 := by rw [c]; exact reference e s
  have e₁ : (C*R)*(R*(D-P))=C*(D-P) := by rw [← mul_assoc,mul_assoc C,rr,mul_one]
  change 0 ≤ pfaffian e (C*(D-P))/pfaffian e (C*R)
  rw [← e₁]
  refine Majorana.nonnegative e (C*R) (R*G) (R*(D-P)) cn ?_ hG ?_ ?_ ?_
    (by rwa [cg]) (by rwa [cg]) ?_
  · rw [← mul_assoc,← r,mul_assoc G,rr,mul_one,g]
  · rw [cg,transpose_mul,b,rt,← mul_assoc,mul_assoc G,rc,← mul_assoc,
      mul_assoc _ R,rr,mul_one,k]
  · rw [← mul_assoc,← r,mul_assoc G,rr,mul_one,mul_sub]
    exact h.sub hP
  · rw [e₁,transpose_mul,rt,mul_assoc,← mul_assoc R,rc,mul_assoc C,rr,mul_one,
      transpose_sub,tp,sub_mul,u,cp,mul_sub]
  · obtain ⟨V,hv,hd⟩ := d
    have z : R*(D-P)=(1/2:ℝ) • (1+R*V) := by
      rw [hd,ep,← smul_sub,add_sub_sub_cancel, mul_smul_comm,mul_add,rr,add_comm]
    rw [z]
    exact Majorana.accretive _ (by rw [star_mul,rs,mul_assoc,← mul_assoc R,rr,one_mul,hv])

variable {N : ℕ+}

/-- One of the six ordered pairs at a site, labeled by color and chirality. -/
abbrev Pair (N : ℕ+) := Lattice N × Fin 3 × Bool

theorem nonnegative (cut : Lattice N) (U : GaugeField N) (h : Regular U) (s : Finset (Pair N)) :
    0 ≤ (-1:ℂ)^s.card *
      (berezin (gaussian (onSpin chargeConj*(overlap cut U-mask (pairs N) s)))/massIntegral N) := by
  let G := onSpin (N:=N) gammaFive
  have b : Gᵀ=G := by rw [show G=onSpin (N:=N) gammaFive from rfl,spin_transpose,five_transpose]
  have a : IsSelfAdjoint G := five_hermitian
  have q : IsSelfAdjoint (G*overlap cut U) := by
    have e : G*overlap cut U=G-chiralGenerator cut U := by
      rw [chiralGenerator,mul_sub,mul_one,sub_sub_cancel]
    rw [e]
    exact a.sub (generator_hermitian cut U h)
  have z : G*reflect (pairs N) s=reflect (pairs N) s*G := by
    ext p q
    rw [reflect,mul_diagonal,diagonal_mul]
    by_cases t : p=q
    · rw [t,mul_comm]
    have v : G p q=0 := by
      obtain ⟨x,i,m⟩ := p
      obtain ⟨y,j,n⟩ := q
      by_cases l : x=y ∧ m=n
      · obtain ⟨rfl,rfl⟩ := l
        have ij : i≠j := by rintro rfl; exact t rfl
        fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) | simp [G,onSpin,gammaFive]
      by_cases e : x=y
      · have ne : m≠n := fun z => l ⟨e,z⟩
        simp [G,onSpin,e,Matrix.one_apply_ne ne]
      simp [G,onSpin,e]
    rw [v,zero_mul,mul_zero]
  obtain ⟨V,t,_,e⟩ := overlap_form cut U h
  have p := ratio (pairs N) s _ G _ charge_pairing
    (by unfold G; rw [spin_mul,five_sq,spin_one]) a b five_comm q
    (overlap_transpose cut U h) Majorana.grade.1 Majorana.grade.2 z ⟨V,t,e⟩
  rw [Majorana.normalize,charge_pairing]
  rw [charge_pairing,sign,div_mul_eq_div_div_swap,div_eq_inv_mul,← inv_pow,inv_neg,inv_one] at p
  exact p

end
end Paper.PairFlip
