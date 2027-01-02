import TargetBareCloverRadialFunctionalThin432
import TargetBareCloverExteriorWordReadThin432
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact ordered finite bare gauge-word first-jet price on the actual
constant-curvature radial test. The derivative is paid per actual stored
link coordinate, not by the ambient period or a repeated-label quotient. -/
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open Matrix Complex
noncomputable section

abbrev PhysicalEntry := (Point × Fin 4) × Fin 2 × Fin 2

def radialEntry (i j:Fin 4)(e:PhysicalEntry)(t:ℝ):ℂ:=
  (radialLinks i j t e.1).val e.2.1 e.2.2

def radialEntryPrice (i j:Fin 4)(e:PhysicalEntry):ℝ:=
  |radialPotential i j e.1.1 e.1.2|

theorem radialEntryZeroNorm (i j:Fin 4)(e:PhysicalEntry):
    ‖radialEntry i j e 0‖≤1:=by
  rcases e with ⟨l,a,b⟩
  fin_cases a <;> fin_cases b <;> simp [radialEntry,radialLinks,radialPhase]

private theorem radialComplexExpDerivative (c:ℂ):
    HasDerivAt (fun t:ℝ=>Complex.exp ((t:ℂ)*c)) c 0:=by
  have h : HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).ofReal_comp
  simpa using (h.mul_const c).cexp

theorem radialEntryDerivative (i j:Fin 4)(e:PhysicalEntry):
    ∃d:ℂ,HasDerivAt (radialEntry i j e) d 0 ∧ ‖d‖≤radialEntryPrice i j e:=by
  rcases e with ⟨l,a,b⟩
  let c:ℝ:=radialPotential i j l.1 l.2
  have h0:HasDerivAt (fun t:ℝ=>Complex.exp ((t:ℂ)*((c:ℂ)*I))) ((c:ℂ)*I) 0:=
    radialComplexExpDerivative _
  have h1:HasDerivAt (fun t:ℝ=>Complex.exp ((t:ℂ)*(-(c:ℂ)*I))) (-(c:ℂ)*I) 0:=
    radialComplexExpDerivative _
  fin_cases a <;> fin_cases b
  · refine ⟨(c:ℂ)*I,?_,?_⟩
    · have he:radialEntry i j (l,0,0)=(fun t:ℝ=>Complex.exp ((t:ℂ)*((c:ℂ)*I))):=by
        funext t
        simp [radialEntry,radialLinks,radialPhase,c,Complex.ofReal_mul,mul_assoc]
      change HasDerivAt (radialEntry i j (l,0,0)) ((c:ℂ)*I) 0
      rw [he];exact h0
    · simp [radialEntryPrice,c,norm_mul]
  · refine ⟨0,?_,by simp [radialEntryPrice]⟩
    change HasDerivAt (fun _ : ℝ => (0:ℂ)) 0 0
    exact hasDerivAt_const (0:ℝ) (0:ℂ)
  · refine ⟨0,?_,by simp [radialEntryPrice]⟩
    change HasDerivAt (fun _ : ℝ => (0:ℂ)) 0 0
    exact hasDerivAt_const (0:ℝ) (0:ℂ)
  · refine ⟨-(c:ℂ)*I,?_,?_⟩
    · have he:radialEntry i j (l,1,1)=(fun t:ℝ=>Complex.exp ((t:ℂ)*(-(c:ℂ)*I))):=by
        funext t
        simp [radialEntry,radialLinks,radialPhase,c,Complex.ofReal_mul,mul_assoc,neg_mul,mul_neg]
      change HasDerivAt (radialEntry i j (l,1,1)) (-(c:ℂ)*I) 0
      rw [he];exact h1
    · simp [radialEntryPrice,c,norm_mul]

def radialGaugeWord (i j:Fin 4)(w:List PhysicalEntry)(t:ℝ):ℂ:=
  (w.map (fun e=>radialEntry i j e t)).prod

def radialGaugeWordPrice (i j:Fin 4)(w:List PhysicalEntry):ℝ:=
  (w.map (radialEntryPrice i j)).sum

theorem radialGaugeWordZeroNorm (i j:Fin 4)(w:List PhysicalEntry):
    ‖radialGaugeWord i j w 0‖≤1:=by
  induction w with
  | nil=>simp [radialGaugeWord]
  | cons e w ih=>
    change ‖radialEntry i j e 0*radialGaugeWord i j w 0‖≤1
    rw [norm_mul]
    exact (mul_le_mul (radialEntryZeroNorm i j e) ih (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem radialGaugeWordDerivative (i j:Fin 4)(w:List PhysicalEntry):
    ∃d:ℂ,HasDerivAt (radialGaugeWord i j w) d 0 ∧ ‖d‖≤radialGaugeWordPrice i j w:=by
  induction w with
  | nil=>
    refine ⟨0,?_,by simp [radialGaugeWordPrice]⟩
    change HasDerivAt (fun _ : ℝ => (1:ℂ)) 0 0
    exact hasDerivAt_const (0:ℝ) (1:ℂ)
  | cons e w ih=>
    obtain ⟨d,hd,hPrice⟩:=radialEntryDerivative i j e
    obtain ⟨d',hd',hPrice'⟩:=ih
    refine ⟨d*radialGaugeWord i j w 0+radialEntry i j e 0*d',?_,?_⟩
    · exact hd.mul hd'
    · change ‖d*radialGaugeWord i j w 0+radialEntry i j e 0*d'‖≤_
      calc
        _≤‖d*radialGaugeWord i j w 0‖+‖radialEntry i j e 0*d'‖:=norm_add_le _ _
        _=‖d‖*‖radialGaugeWord i j w 0‖+‖radialEntry i j e 0‖*‖d'‖:=by rw [norm_mul,norm_mul]
        _≤‖d‖*1+1*‖d'‖:=add_le_add
          (mul_le_mul_of_nonneg_left (radialGaugeWordZeroNorm i j w) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (radialEntryZeroNorm i j e) (norm_nonneg _))
        _≤radialGaugeWordPrice i j (e::w):=by
          simpa [radialGaugeWordPrice] using add_le_add hPrice hPrice'

theorem radialEntryPriceByRoot (i j:Fin 4)(e:PhysicalEntry):
    radialEntryPrice i j e≤
      (|(e.1.1 i:ℝ)-1|+|(e.1.1 j:ℝ)-1|)/2:=by
  unfold radialEntryPrice radialPotential
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_sub _ _).trans
  apply add_le_add
  · split_ifs <;> simp
  · split_ifs <;> simp

theorem radialGaugeWordFirstExteriorDerivative (i j:Fin 4)
    (w:List PhysicalEntry)(r:List PhysicalLetter)(α:Fin 4)(a:Fin 3):
    ∃d:ℂ,HasDerivAt
      (fun t:ℝ=>first α a (radialGaugeWord i j w t • physicalExteriorWord r)) d 0 ∧
      ‖d‖≤radialGaugeWordPrice i j w:=by
  obtain ⟨d,hd,hp⟩:=radialGaugeWordDerivative i j w
  have hR:‖first α a (physicalExteriorWord r)‖≤1:=by
    rw [physicalWordFirst]
    cases r with
    | nil=>simp
    | cons q r=>cases r <;> simp [physicalLetterDelta] <;> split_ifs <;> simp
  refine ⟨d*first α a (physicalExteriorWord r),?_,?_⟩
  · simpa [map_smul,smul_eq_mul] using hd.mul_const (first α a (physicalExteriorWord r))
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans (by simpa using hp)

end
end TargetBareClover
#print axioms TargetBareClover.radialGaugeWordDerivative
#print axioms TargetBareClover.radialGaugeWordFirstExteriorDerivative
