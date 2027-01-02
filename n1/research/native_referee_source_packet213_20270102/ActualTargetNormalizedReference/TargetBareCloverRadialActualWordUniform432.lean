import TargetBareCloverRadialGaugeWordThin432
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Exact radial derivative on every ordered physical target stored
matrix-entry word for ALL real radial parameters. The per-occurrence
logarithmic slope is the true lifted affine potential at that stored
link; off-diagonal entries vanish identically. The raw first exterior
coefficient retains the full ordered physical letter roster. A weighted
absolute original word-bank supplier, not manufactured below, gives
literal termwise first coefficient read by the derivative Tsum theorem. -/
namespace TargetBareClover
open TargetReconstruction Paper TargetReconstruction.BareTurned Matrix Complex
noncomputable section

def radialEntrySlope432 (i j:Fin 4)(e:PhysicalEntry):ℂ:=
  if e.2.1=0 then (radialPotential i j e.1.1 e.1.2:ℂ)*I
  else -(radialPotential i j e.1.1 e.1.2:ℂ)*I

theorem radialEntryFormula432 (i j:Fin 4)(e:PhysicalEntry)(t:ℝ):
    radialEntry i j e t=
      if e.2.1=e.2.2 then Complex.exp ((t:ℂ)*radialEntrySlope432 i j e) else 0:=by
  rcases e with ⟨l,a,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [radialEntry,radialLinks,radialPhase,radialEntrySlope432,Complex.ofReal_mul,mul_assoc,neg_mul,mul_neg]

theorem radialEntrySlopeRe432(i j:Fin 4)(e:PhysicalEntry):
    (radialEntrySlope432 i j e).re=0:=by
  unfold radialEntrySlope432
  split_ifs <;> simp [Complex.mul_re,neg_mul]

theorem radialEntrySlopePrice432(i j:Fin 4)(e:PhysicalEntry):
    ‖radialEntrySlope432 i j e‖=radialEntryPrice i j e:=by
  unfold radialEntrySlope432 radialEntryPrice
  split_ifs <;> simp [norm_mul,neg_mul]

theorem radialEntryNorm432(i j:Fin 4)(e:PhysicalEntry)(t:ℝ):
    ‖radialEntry i j e t‖≤1:=by
  rw [radialEntryFormula432]
  split_ifs
  · rw [Complex.norm_exp,Complex.mul_re,radialEntrySlopeRe432]
    simp
  · simp

theorem radialEntryHasDeriv432(i j:Fin 4)(e:PhysicalEntry)(t:ℝ):
    HasDerivAt (radialEntry i j e) (radialEntry i j e t*radialEntrySlope432 i j e) t:=by
  have he:radialEntry i j e=(fun t:ℝ=>if e.2.1=e.2.2 then
      Complex.exp ((t:ℂ)*radialEntrySlope432 i j e) else 0):=funext (radialEntryFormula432 i j e)
  rw [he]
  by_cases h:e.2.1=e.2.2
  · simp only [if_pos h]
    have hd : HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa using (hd.mul_const (radialEntrySlope432 i j e)).cexp
  · simp only [if_neg h,zero_mul]
    exact hasDerivAt_const t (0:ℂ)

def radialGaugeWordSlope432(i j:Fin 4)(w:List PhysicalEntry):ℂ:=
  (w.map (radialEntrySlope432 i j)).sum

theorem radialGaugeWordSlopePrice432(i j:Fin 4)(w:List PhysicalEntry):
    ‖radialGaugeWordSlope432 i j w‖≤radialGaugeWordPrice i j w:=by
  induction w with
  | nil=>simp [radialGaugeWordSlope432,radialGaugeWordPrice]
  | cons e w ih=>
    change ‖radialEntrySlope432 i j e+radialGaugeWordSlope432 i j w‖≤
      radialEntryPrice i j e+radialGaugeWordPrice i j w
    exact (norm_add_le _ _).trans (add_le_add (radialEntrySlopePrice432 i j e).le ih)

theorem radialGaugeWordNorm432(i j:Fin 4)(w:List PhysicalEntry)(t:ℝ):
    ‖radialGaugeWord i j w t‖≤1:=by
  induction w with
  | nil=>simp [radialGaugeWord]
  | cons e w ih=>
    change ‖radialEntry i j e t*radialGaugeWord i j w t‖≤1
    rw [norm_mul]
    exact (mul_le_mul (radialEntryNorm432 i j e t) ih (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem radialGaugeWordHasDeriv432(i j:Fin 4)(w:List PhysicalEntry)(t:ℝ):
    HasDerivAt (radialGaugeWord i j w)
      (radialGaugeWord i j w t*radialGaugeWordSlope432 i j w) t:=by
  induction w with
  | nil=>
    change HasDerivAt (fun _ : ℝ => (1:ℂ)) (1*0) t
    simpa using hasDerivAt_const t (1:ℂ)
  | cons e w ih=>
    have hd:HasDerivAt (fun u:ℝ=>radialEntry i j e u*radialGaugeWord i j w u)
      ((radialEntry i j e t*radialEntrySlope432 i j e)*radialGaugeWord i j w t+
        radialEntry i j e t*(radialGaugeWord i j w t*radialGaugeWordSlope432 i j w)) t:=
      (radialEntryHasDeriv432 i j e t).mul ih
    change HasDerivAt (fun u:ℝ=>radialEntry i j e u*radialGaugeWord i j w u)
      ((radialEntry i j e t*radialGaugeWord i j w t)*
        (radialEntrySlope432 i j e+radialGaugeWordSlope432 i j w)) t
    convert hd using 1 <;> ring

theorem physicalExteriorFirstNorm432(α:Fin 4)(a:Fin 3)(r:List PhysicalLetter):
    ‖first α a (physicalExteriorWord r)‖≤1:=by
  rw [physicalWordFirst]
  cases r with
  | nil=>simp
  | cons q r=>cases r <;> simp [physicalLetterDelta] <;> split_ifs <;> simp

variable {ι:Type}

def radialActualFirstWordRead432(i j α:Fin 4)(a:Fin 3)
    (c:ℂ)(w:List PhysicalEntry)(r:List PhysicalLetter)(t:ℝ):ℂ:=
  c*(radialGaugeWord i j w t*first α a (physicalExteriorWord r))

theorem radialActualFirstWordDerivative432(i j α:Fin 4)(a:Fin 3)
    (c:ℂ)(w:List PhysicalEntry)(r:List PhysicalLetter)(t:ℝ):
    HasDerivAt (radialActualFirstWordRead432 i j α a c w r)
      (c*((radialGaugeWord i j w t*radialGaugeWordSlope432 i j w)*first α a (physicalExteriorWord r))) t:=by
  exact ((radialGaugeWordHasDeriv432 i j w t).mul_const _).const_mul _

theorem radialActualFirstWordDerivativeBound432(i j α:Fin 4)(a:Fin 3)
    (c:ℂ)(w:List PhysicalEntry)(r:List PhysicalLetter)(t:ℝ):
    ‖c*((radialGaugeWord i j w t*radialGaugeWordSlope432 i j w)*first α a (physicalExteriorWord r))‖≤
      ‖c‖*radialGaugeWordPrice i j w:=by
  simp only [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h1:=mul_le_mul (radialGaugeWordNorm432 i j w t) (radialGaugeWordSlopePrice432 i j w)
    (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h2:=mul_le_mul_of_nonneg_left (physicalExteriorFirstNorm432 α a r)
    (mul_nonneg (norm_nonneg (radialGaugeWord i j w t)) (norm_nonneg (radialGaugeWordSlope432 i j w)))
  exact h2.trans (by simpa using h1)

theorem radialActualFirstWordTsum432(i j α:Fin 4)(a:Fin 3)
    (c:ι→ℂ)(w:ι→List PhysicalEntry)(r:ι→List PhysicalLetter)
    (hAbs:Summable (fun z=>‖c z‖))
    (hPrice:Summable (fun z=>‖c z‖*radialGaugeWordPrice i j (w z))) (t:ℝ) :
    HasDerivAt (fun u:ℝ=>∑'z,radialActualFirstWordRead432 i j α a (c z) (w z) (r z) u)
      (∑'z,c z*((radialGaugeWord i j (w z) t*radialGaugeWordSlope432 i j (w z))*first α a (physicalExteriorWord (r z)))) t:=by
  refine hasDerivAt_tsum (𝕜:=ℝ) (F:=ℂ)
    (g:=fun z u=>radialActualFirstWordRead432 i j α a (c z) (w z) (r z) u)
    (g':=fun z u=>c z*((radialGaugeWord i j (w z) u*radialGaugeWordSlope432 i j (w z))*first α a (physicalExteriorWord (r z))))
    (y₀:=0) hPrice ?_ ?_ ?_ t
  · intro z u;exact radialActualFirstWordDerivative432 i j α a (c z) (w z) (r z) u
  · intro z u;exact radialActualFirstWordDerivativeBound432 i j α a (c z) (w z) (r z) u
  · apply hAbs.of_norm_bounded
    intro z
    simp only [radialActualFirstWordRead432,norm_mul]
    have hh:=mul_le_mul (radialGaugeWordNorm432 i j (w z) 0) (physicalExteriorFirstNorm432 α a (r z))
      (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul,mul_one] using mul_le_mul_of_nonneg_left hh (norm_nonneg (c z))
end
end TargetBareClover
#print axioms TargetBareClover.radialGaugeWordHasDeriv432
#print axioms TargetBareClover.radialActualFirstWordTsum432
