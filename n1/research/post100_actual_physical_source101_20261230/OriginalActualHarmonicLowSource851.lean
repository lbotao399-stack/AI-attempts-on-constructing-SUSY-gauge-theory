import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Original Source(2)-(3), balanced rank-eight low cluster on the actual
controlled smooth harmonic fiber. d1,d2 are massive quartet heights,
w is the original gauge scalar times the genuine high Pf. P is the
conditional normalized positive four-slot reading (not undivided).
The ONLY normalization is the original ordinary vacuum. -/
namespace XuGap.ActualHarmonicLowSource851
open MeasureTheory
noncomputable section

theorem actualLowQuartetSourceCancellation
    (a c b d1 d2 w n1 n2 P:ℝ)
    (ha:0<a)(hc:0≤c)(hb:0≤b)(hd1:0<d1)(hd2:0≤d2)
    (hd2cap:d2≤c*a)(hw:0≤w)
    (hn1:0≤n1)(hn2:0≤n2)(hn1cap:n1≤a*b)(hn2cap:n2≤a*b)
    (hP:P≤3*n1*n2/d1^2):
    w*d1^2*d2^2*P≤3*c^2*b^2*(w*a^4):=by
  have hd1sq:0<d1^2:=by positivity
  have hcancel:d1^2*P≤3*n1*n2:=by
    simpa [mul_comm] using (le_div_iff₀ hd1sq).mp hP
  have hn12:n1*n2≤(a*b)^2:=by
    simpa [pow_two] using mul_le_mul hn1cap hn2cap hn2 (by positivity : 0≤a*b)
  have hd22:d2^2≤(c*a)^2:=pow_le_pow_left₀ hd2 hd2cap 2
  calc
    _=w*d2^2*(d1^2*P):=by ring
    _≤w*d2^2*(3*n1*n2):=mul_le_mul_of_nonneg_left hcancel (by positivity)
    _=3*w*(d2^2*(n1*n2)):=by ring
    _≤3*w*((c*a)^2*((a*b)^2)):=by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hd22 hn12 (mul_nonneg hn1 hn2) (by positivity)) (by positivity)
    _=_:=by ring

section
variable {Ω:Type*}[MeasurableSpace Ω]
variable (μ:Measure Ω)[IsFiniteMeasure μ]
def ordinaryVacuum (w d1 d2:Ω→ℝ)(x:Ω):ℝ:=w x*(d1 x)^2*(d2 x)^2
def completePairedReading (w d1 d2 P:Ω→ℝ)(x:Ω):ℝ:=ordinaryVacuum w d1 d2 x*P x

/-- One actual harmonic fiber: local low-Pf vacuum floor gives
w(θ) ≤ Z L⁸/a⁴, and the same source is integrated with the ordinary
vacuum Z. No separate positive-source divisor. -/
theorem actualHarmonicFiberSource (w d1 d2 P n1 n2:Ω→ℝ)
    (a c b L:ℝ)(ha:0<a)(hc:0≤c)(hb:0≤b)(_hL:0≤L)
    (s:Set Ω)(hs:MeasurableSet s)
    (hZ:0<∫ x,ordinaryVacuum w d1 d2 x ∂μ)
    (hInt:IntegrableOn (completePairedReading w d1 d2 P) s μ)
    (hW:∀ x∈s,0≤w x ∧ w x≤(∫ y,ordinaryVacuum w d1 d2 y ∂μ)*L^8/a^4)
    (hrows:∀ x∈s,0<d1 x ∧ 0≤d2 x ∧ d2 x≤c*a ∧
      0≤n1 x ∧ 0≤n2 x ∧ n1 x≤a*b ∧ n2 x≤a*b ∧ P x≤3*n1 x*n2 x/(d1 x)^2):
    (∫ x in s,completePairedReading w d1 d2 P x ∂μ)/
      (∫ x,ordinaryVacuum w d1 d2 x ∂μ)≤3*c^2*b^2*L^8*μ.real s:=by
  let Z:=∫ x,ordinaryVacuum w d1 d2 x ∂μ
  have hZp:0<Z:=hZ
  let C:=3*c^2*b^2*L^8*Z
  have hp:∀ x∈s,completePairedReading w d1 d2 P x≤C:=by
    intro x hx
    obtain ⟨hd1,hd2,hd2cap,hn1,hn2,hn1cap,hn2cap,hP⟩:=hrows x hx
    have h:=actualLowQuartetSourceCancellation a c b (d1 x) (d2 x) (w x) (n1 x) (n2 x) (P x)
      ha hc hb hd1 hd2 hd2cap (hW x hx).1 hn1 hn2 hn1cap hn2cap hP
    have hwa:w x*a^4≤Z*L^8:=by
      exact (le_div_iff₀ (by positivity : 0<a^4)).mp (hW x hx).2
    calc
      _≤3*c^2*b^2*(w x*a^4):=h
      _≤3*c^2*b^2*(Z*L^8):=mul_le_mul_of_nonneg_left hwa (by positivity)
      _=C:=by dsimp [C]; ring
  have hi: IntegrableOn (fun _ : Ω=>C) s μ:=integrable_const C
  have hm:=setIntegral_mono_on hInt hi hs hp
  have hmass:(∫ _x in s,C ∂μ)=μ.real s*C:=by simp [Measure.real,smul_eq_mul]
  rw [hmass] at hm
  change (∫ x in s,completePairedReading w d1 d2 P x ∂μ)/Z≤_
  apply (div_le_iff₀ hZp).2
  convert hm using 1
  dsimp [C]
  ring
end

/-- Reassemble the actual harmonic fibers using their ordinary sea
weights. Source can already include its true event mask. The product
represents the same Haar quotient/Fubini law, not a fresh fit. -/
theorem actualHarmonicFiberGlobal
    {Y Ω:Type*}[MeasurableSpace Y][MeasurableSpace Ω]
    (ν:Measure Y)(μ:Measure Ω)[SFinite ν][SFinite μ]
    (source vacuum:Y×Ω→ℝ)(ε:ℝ)
    (hS:Integrable source (ν.prod μ))(hV:Integrable vacuum (ν.prod μ))
    (hZ:0<∫ z,vacuum z ∂ν.prod μ)
    (hFiber:∀ᵐ y∂ν,(∫ x,source (y,x) ∂μ)≤ε*(∫ x,vacuum (y,x) ∂μ)):
    (∫ z,source z ∂ν.prod μ)/(∫ z,vacuum z ∂ν.prod μ)≤ε:=by
  apply (div_le_iff₀ hZ).2
  rw [integral_prod _ hS,integral_prod _ hV,←integral_const_mul]
  exact integral_mono_ae hS.integral_prod_left (hV.integral_prod_left.const_mul _) hFiber
end
end XuGap.ActualHarmonicLowSource851
#print axioms XuGap.ActualHarmonicLowSource851.actualLowQuartetSourceCancellation
#print axioms XuGap.ActualHarmonicLowSource851.actualHarmonicFiberSource
#print axioms XuGap.ActualHarmonicLowSource851.actualHarmonicFiberGlobal
