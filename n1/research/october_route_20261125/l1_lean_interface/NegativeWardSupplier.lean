import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace NegativeWardSupplier

theorem orientation (s1 s2 t1 t2 : ℝ) :
    t1*(s2+2*t2)-t2*(s1+2*t1)=s2*t1-s1*t2 := by ring

theorem normalized_two_history (Z s1 s2 t1 t2 c1 c2 fit : ℝ)
    (hfit : (c1*t2-c2*t1)*fit=s2*t1-s1*t2) :
    (Z*s2)*(Z*t1)-(Z*s1)*(Z*t2) =
      ((Z*c1)*(Z*t2)-(Z*c2)*(Z*t1))*fit := by
  calc
    _ = Z^2*(s2*t1-s1*t2) := by ring
    _ = Z^2*((c1*t2-c2*t1)*fit) := by rw [hfit]
    _ = _ := by ring

theorem scaled_factorization (R Z C P delta mfit m D Q : ℝ)
    (hZ : Z≠0) (hC : C≠0)
    (hP : P=delta*mfit)
    (hD : D=R^9*delta/(Z^2*C^2))
    (hQ : Q=R^4*(mfit-m)) :
    R^13*P/(Z^2*C^2)=D*(Q+R^4*m) := by
  rw [hP,hD,hQ]
  field_simp
  ring

theorem strip_bounds (R beta b m : ℝ) (_hb : 0<beta)
    (hm : -b/beta≤m) (hm' : m≤0) :
    -(b*R^4/beta)≤R^4*m ∧ R^4*m≤0 := by
  have h := mul_le_mul_of_nonneg_left hm (by positivity : 0≤R^4)
  have h' := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤R^4) hm'
  constructor
  · calc
      -(b*R^4/beta) = R^4*(-b/beta) := by ring
      _ ≤ _ := h
  · exact h'

theorem product_error (D M x eD eM q : ℝ)
    (hd : |D-2|≤eD) (hm : |M-21/2|≤eM) (hx : |x|≤q) :
    |D*(M+x)-21|≤(21/2)*eD+(2+eD)*(eM+q) := by
  have hD' : |D|≤2+eD := by
    have h := abs_add_le (D-2) (2:ℝ)
    have he : D-2+2=D := by ring
    rw [he,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    linarith
  have hM' : |M-21/2+x|≤eM+q := (abs_add_le _ _).trans (add_le_add hm hx)
  have hE : 0≤eM+q := le_trans (abs_nonneg _) hM'
  have hid : D*(M+x)-21=(21/2)*(D-2)+D*(M-21/2+x) := by ring
  rw [hid]
  calc
    _ ≤ |(21/2:ℝ)*(D-2)|+|D*(M-21/2+x)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤21/2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
        (mul_le_mul hD' hM' (abs_nonneg _) (le_trans (abs_nonneg _) hD'))

theorem uniform_epsilon_budget (eD eM q eps : ℝ)
    (he : 0<eps) (hE : eps≤1)
    (_hd : 0≤eD) (hm : 0≤eM) (hq : 0≤q)
    (hD : eD≤eps/20) (hM : eM≤eps/20) (hQ : q≤eps/20) :
    (21/2)*eD+(2+eD)*(eM+q)<eps := by
  have h1 : 2+eD≤3 := by linarith
  have h2 : eM+q≤eps/10 := by linarith
  have hm1 := mul_le_mul h1 h2 (show 0≤eM+q by positivity) (by norm_num : (0:ℝ)≤3)
  linarith only [hm1,hD,he]

theorem positive_box (D M x : ℝ)
    (hd : |D-2|≤1/4) (hm : |M-21/2|≤1/4) (hx : -1/4≤x) (hx' : x≤0) :
    35/2≤D*(M+x) ∧ D*(M+x)≤387/16 := by
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  obtain ⟨hm1,hm2⟩ := abs_le.mp hm
  have hD1 : 7/4≤D := by linarith
  have hD2 : D≤9/4 := by linarith
  have hM1 : 10≤M+x := by linarith
  have hM2 : M+x≤43/4 := by linarith
  constructor
  · have h := mul_le_mul hD1 hM1 (by norm_num : (0:ℝ)≤10) (by linarith : 0≤D)
    linarith
  · have h := mul_le_mul hD2 hM2 (by linarith : 0≤M+x) (by norm_num : (0:ℝ)≤9/4)
    linarith

theorem positive_general (D M x eD eM q : ℝ)
    (hd : |D-2|≤eD) (hm : |M-21/2|≤eM) (hx : -q≤x)
    (hD : eD<2) (hM : eM+q<21/2) :
    0<(2-eD)*(21/2-eM-q) ∧
      (2-eD)*(21/2-eM-q)≤D*(M+x) := by
  obtain ⟨hd1,_⟩ := abs_le.mp hd
  obtain ⟨hm1,_⟩ := abs_le.mp hm
  have h1 : 0<2-eD := by linarith
  have h2 : 0<21/2-eM-q := by linarith
  exact ⟨mul_pos h1 h2,mul_le_mul (by linarith) (by linarith) h2.le (by linarith)⟩

theorem physical_scale_constants (beta pi g2 C : ℝ)
    (hb : beta≠0) (hp : pi≠0)
    (hg : g2=4/beta) (hc : C=9/(8*pi^2)) :
    (4*g2*C)^2=324/(beta^2*pi^4) ∧
    (35/2)*(4*g2*C)^2=5670/(beta^2*pi^4) ∧
    (7/4)*(4*g2*C)^2=567/(beta^2*pi^4) := by
  rw [hg,hc]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem fixed_mass_exit (b beta d : ℝ) (hb : 0<beta) (hd : 0<d)
    (h : b/d<beta) :
    -d < -b/beta := by
  have hh : b<beta*d := (div_lt_iff₀ hd).mp h
  have h' : b/beta<d := (div_lt_iff₀ hb).mpr (by nlinarith only [hh])
  rw [neg_div]
  exact neg_lt_neg h'

theorem cap_clock_exit (b logN : ℝ) (hb : b<77/100) (hlog : 12474/25≤logN) :
    -(1/2592:ℝ)< -b/(4*logN) := by
  have hp : 0<4*logN := by linarith
  apply fixed_mass_exit b (4*logN) (1/2592) hp (by norm_num)
  norm_num
  linarith

theorem root_outside_strip (b beta R : ℝ)
    (_hb : 0<beta) (hR : 0<R) (h : b*R^4/beta<21/2) :
    -(21/(2*R^4))< -b/beta := by
  have hR4 : 0<R^4 := by positivity
  have hh : b/beta < 21/(2*R^4) := by
    have hh := (lt_div_iff₀ hR4).2 (show b/beta*R^4<21/2 by
      calc
        b/beta*R^4 = b*R^4/beta := by ring
        _ < _ := h)
    calc
      _ < (21/2)/R^4 := hh
      _ = _ := by ring
  rw [neg_div]
  exact neg_lt_neg hh

theorem power_comparison (R beta : ℝ) (hR : 1≤R) (hb : 0<beta) :
    R^4/beta≤R^56/beta := by
  apply div_le_div_of_nonneg_right _ hb.le
  have h : 1≤R^52 := one_le_pow₀ hR
  have hp := mul_le_mul_of_nonneg_left h (show 0≤R^4 by positivity)
  simpa only [mul_one, ← pow_add] using hp

theorem raw_positive_from_box (R Z C P delta D M x : ℝ)
    (hR : 0<R) (hZ : 0<Z) (hC : 0<C)
    (hP : R^13*P/(Z^2*C^2)=D*(M+x))
    (hdelta : D=R^9*delta/(Z^2*C^2))
    (hd : |D-2|≤1/4) (hm : |M-21/2|≤1/4) (hx : -1/4≤x) (hx' : x≤0) :
    (35/2)*Z^2*C^2/R^13≤P ∧ 0<P ∧
    (7/4)*Z^2*C^2/R^9≤delta ∧ 0<delta := by
  have hn : 0<Z^2*C^2 := by positivity
  have h13 : 0<R^13 := by positivity
  have h9 : 0<R^9 := by positivity
  have hl := (positive_box D M x hd hm hx hx').1
  rw [← hP] at hl
  have hl' := (le_div_iff₀ hn).mp hl
  have hP' : (35/2)*Z^2*C^2/R^13≤P := (div_le_iff₀ h13).mpr (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hl')
  have hd' : 7/4≤D := by have hh := (abs_le.mp hd).1; linarith
  rw [hdelta] at hd'
  have hδ' := (le_div_iff₀ hn).mp hd'
  have hδ : (7/4)*Z^2*C^2/R^9≤delta := (div_le_iff₀ h9).mpr (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hδ')
  exact ⟨hP', lt_of_lt_of_le (by positivity) hP', hδ, lt_of_lt_of_le (by positivity) hδ⟩

theorem uniform_strip_implication {I : Type*} (S : Set I) (D Q x : I→ℝ)
    (eD eQ q eps : ℝ) (he : 0<eps) (he1 : eps≤1)
    (hd : 0≤eD) (hq : 0≤eQ) (hx : 0≤q)
    (hD : eD≤eps/20) (hQ : eQ≤eps/20) (hX : q≤eps/20)
    (h : ∀ i∈S, |D i-2|≤eD ∧ |Q i-21/2|≤eQ ∧ |x i|≤q) :
    ∀ i∈S, |D i*(Q i+x i)-21|<eps := by
  intro i hi
  obtain ⟨hiD,hiQ,hiX⟩ := h i hi
  exact (product_error (D i) (Q i) (x i) eD eQ q hiD hiQ hiX).trans_lt
    (uniform_epsilon_budget eD eQ q eps he he1 hd hq hx hD hQ hX)

#print axioms power_comparison
#print axioms raw_positive_from_box
#print axioms uniform_strip_implication
#print axioms orientation
#print axioms normalized_two_history
#print axioms scaled_factorization
#print axioms strip_bounds
#print axioms product_error
#print axioms uniform_epsilon_budget
#print axioms positive_box
#print axioms positive_general
#print axioms physical_scale_constants
#print axioms fixed_mass_exit
#print axioms cap_clock_exit
#print axioms root_outside_strip
end NegativeWardSupplier
