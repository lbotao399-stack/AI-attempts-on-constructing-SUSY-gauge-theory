import Paper.Step02
import Mathlib.Tactic

noncomputable section
open Complex Matrix
open scoped Matrix

namespace Paper.FreeWardReference851

def p (i : Fin 4) : ℂ := if i=0 then 1 else if i=3 then I else 0
def q (i : Fin 4) : ℂ := if i=0 then -1 else if i=3 then I else 0
def a (i : Fin 4) : ℂ := if i=1 then 1 else 0
def u (i : Fin 4) : ℂ := if i=2 then 1 else if i=3 then -1 else 0
def bilDot (x y : Fin 4 → ℂ) : ℂ := ∑ i, x i * y i
def entry : ℕ → ℕ → ℕ → ℂ
  | 0,0,3 => -I
  | 0,1,2 => -I
  | 0,2,1 => I
  | 0,3,0 => I
  | 1,0,3 => -1
  | 1,1,2 => 1
  | 1,2,1 => 1
  | 1,3,0 => -1
  | 2,0,2 => -I
  | 2,1,3 => I
  | 2,2,0 => I
  | 2,3,1 => -I
  | 3,0,2 => 1
  | 3,1,3 => 1
  | 3,2,0 => 1
  | 3,3,1 => 1
  | _,_,_ => 0

theorem gammaPolar : (gamma 1 *ᵥ u) 0 = 1 := by
  change (∑ j : Fin 4, gamma 1 0 j * u j) = 1
  rw [Fin.sum_univ_four]
  change (0:ℂ)*0 + 0*0 + 0*1 + (-1)*(-1) = 1
  ring

theorem nonzeroCurrentPolar : ((-8:ℂ) • (gamma 1 *ᵥ u)) 0 ≠ 0 := by
  change (-8:ℂ) * (gamma 1 *ᵥ u) 0 ≠ 0
  rw [gammaPolar]
  norm_num

theorem polarizations :
    bilDot p p = 0 ∧ bilDot q q = 0 ∧
    bilDot p a = 0 ∧ bilDot q a = 0 ∧ bilDot p q = -2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold bilDot <;> rw [Fin.sum_univ_four]
  · change (1:ℂ)*1 + 0*0 + 0*0 + I*I = 0
    rw [I_mul_I]; ring
  · change (-1:ℂ)*(-1) + 0*0 + 0*0 + I*I = 0
    rw [I_mul_I]; ring
  · change (1:ℂ)*0 + 0*1 + 0*0 + I*0 = 0
    ring
  · change (-1:ℂ)*0 + 0*1 + 0*0 + I*0 = 0
    ring
  · change (1:ℂ)*(-1) + 0*0 + 0*0 + I*I = -2
    rw [I_mul_I]; ring

theorem gammaDiracPolar : gamma 0 *ᵥ u = I • (gamma 3 *ᵥ u) := by
  funext x
  fin_cases x
  · change (∑ j : Fin 4, gamma 0 0 j * u j) = I * (∑ j : Fin 4, gamma 3 0 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (0:ℂ)*0 + 0*0 + 0*1 + (-I)*(-1) = I*(0*0+0*0+1*1+0*(-1))
    ring
  · change (∑ j : Fin 4, gamma 0 1 j * u j) = I * (∑ j : Fin 4, gamma 3 1 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (0:ℂ)*0 + 0*0 + (-I)*1 + 0*(-1) = I*(0*0+0*0+0*1+1*(-1))
    ring
  · change (∑ j : Fin 4, gamma 0 2 j * u j) = I * (∑ j : Fin 4, gamma 3 2 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (0:ℂ)*0 + I*0 + 0*1 + 0*(-1) = I*(1*0+0*0+0*1+0*(-1))
    ring
  · change (∑ j : Fin 4, gamma 0 3 j * u j) = I * (∑ j : Fin 4, gamma 3 3 j * u j)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change I*(0:ℂ) + 0*0 + 0*1 + 0*(-1) = I*(0*0+1*0+0*1+0*(-1))
    ring

theorem gamma0a (v:Fin 4→ℂ) :
    (gamma 0 *ᵥ v) 0 = -(I*v 3) ∧ (gamma 0 *ᵥ v) 1 = -(I*v 2) ∧
    (gamma 0 *ᵥ v) 2 = I*v 1 ∧ (gamma 0 *ᵥ v) 3 = I*v 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  · change (0:ℂ)*v 0+0*v 1+0*v 2+(-I)*v 3 = _
    ring
  · change (0:ℂ)*v 0+0*v 1+(-I)*v 2+0*v 3 = _
    ring
  · change (0:ℂ)*v 0+I*v 1+0*v 2+0*v 3 = _
    ring
  · change I*v 0+(0:ℂ)*v 1+0*v 2+0*v 3 = _
    ring

theorem gamma1a (v:Fin 4→ℂ) :
    (gamma 1 *ᵥ v) 0 = -(v 3) ∧ (gamma 1 *ᵥ v) 1 = v 2 ∧
    (gamma 1 *ᵥ v) 2 = v 1 ∧ (gamma 1 *ᵥ v) 3 = -(v 0) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  · change (0:ℂ)*v 0+0*v 1+0*v 2+(-1)*v 3 = _
    ring
  · change (0:ℂ)*v 0+0*v 1+1*v 2+0*v 3 = _
    ring
  · change (0:ℂ)*v 0+1*v 1+0*v 2+0*v 3 = _
    ring
  · change (-1:ℂ)*v 0+0*v 1+0*v 2+0*v 3 = _
    ring

theorem gamma3a (v:Fin 4→ℂ) :
    (gamma 3 *ᵥ v) 0 = v 2 ∧ (gamma 3 *ᵥ v) 1 = v 3 ∧
    (gamma 3 *ᵥ v) 2 = v 0 ∧ (gamma 3 *ᵥ v) 3 = v 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  · change (0:ℂ)*v 0+0*v 1+1*v 2+0*v 3 = _
    ring
  · change (0:ℂ)*v 0+0*v 1+0*v 2+1*v 3 = _
    ring
  · change (1:ℂ)*v 0+0*v 1+0*v 2+0*v 3 = _
    ring
  · change (0:ℂ)*v 0+1*v 1+0*v 2+0*v 3 = _
    ring

def Faction (v:Fin 4→ℂ) : Fin 4→ℂ :=
  fun x=>2*(gamma 0 *ᵥ (gamma 1 *ᵥ v)) x+2*I*(gamma 3 *ᵥ (gamma 1 *ᵥ v)) x

def totalAction (v:Fin 4→ℂ):Fin 4→ℂ:=fun x=>2*I*(gamma 3 *ᵥ v) x

theorem Faction_components (v:Fin 4→ℂ) :
    Faction v 0 = 2*I*v 0+2*I*v 1 ∧ Faction v 1 = -2*I*v 1-2*I*v 0 ∧
    Faction v 2 = 2*I*v 2-2*I*v 3 ∧ Faction v 3 = -2*I*v 3+2*I*v 2 := by
  obtain ⟨b0,b1,b2,b3⟩:=gamma1a v
  obtain ⟨a0,a1,a2,a3⟩:=gamma0a (gamma 1 *ᵥ v)
  obtain ⟨c0,c1,c2,c3⟩:=gamma3a (gamma 1 *ᵥ v)
  simp only [Faction,a0,a1,a2,a3,c0,c1,c2,c3,b0,b1,b2,b3]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem referenceDivergence :
    Faction (totalAction u) = 0 ∧ totalAction (Faction u) 0 = -8 := by
  have u0:u 0=0:=rfl; have u1:u 1=0:=rfl
  have u2:u 2=1:=rfl; have u3:u 3=(-1):=rfl
  obtain ⟨c0,c1,c2,c3⟩:=gamma3a u
  obtain ⟨f0,f1,f2,f3⟩:=Faction_components (totalAction u)
  obtain ⟨g0,g1,g2,g3⟩:=Faction_components u
  constructor
  · funext x
    fin_cases x
    · change Faction (totalAction u) 0 = 0
      rw [f0]; simp only [totalAction,c0,c1,u2,u3 ]; ring
    · change Faction (totalAction u) 1 = 0
      rw [f1]; simp only [totalAction,c0,c1,u2,u3]; ring
    · change Faction (totalAction u) 2 = 0
      rw [f2]; simp only [totalAction,c2,c3,u0,u1]; ring
    · change Faction (totalAction u) 3 = 0
      rw [f3]; simp only [totalAction,c2,c3,u0,u1]; ring
  · rw [totalAction,(gamma3a (Faction u)).1,g2,u2,u3]
    calc
      _ = 8*(I*I) := by ring
      _ = _ := by rw [I_mul_I]; ring

def rawF (v:Fin 4→ℂ) : Fin 4→ℂ:=fun x=>∑ ρ,∑ σ,
  (p ρ*a σ-p σ*a ρ)*(gamma ρ *ᵥ (gamma σ *ᵥ v)) x

theorem anticomm01 (v:Fin 4→ℂ) :
    gamma 1 *ᵥ (gamma 0 *ᵥ v) = -(gamma 0 *ᵥ (gamma 1 *ᵥ v)) := by
  obtain ⟨a0,a1,a2,a3⟩:=gamma0a v
  obtain ⟨b0,b1,b2,b3⟩:=gamma1a v
  obtain ⟨c0,c1,c2,c3⟩:=gamma1a (gamma 0 *ᵥ v)
  obtain ⟨d0,d1,d2,d3⟩:=gamma0a (gamma 1 *ᵥ v)
  funext x; fin_cases x
  · change (gamma 1 *ᵥ (gamma 0 *ᵥ v)) 0 = -(gamma 0 *ᵥ (gamma 1 *ᵥ v)) 0
    rw [c0,d0,a3,b3]; ring
  · change (gamma 1 *ᵥ (gamma 0 *ᵥ v)) 1 = -(gamma 0 *ᵥ (gamma 1 *ᵥ v)) 1
    rw [c1,d1,a2,b2]; ring
  · change (gamma 1 *ᵥ (gamma 0 *ᵥ v)) 2 = -(gamma 0 *ᵥ (gamma 1 *ᵥ v)) 2
    rw [c2,d2,a1,b1]
  · change (gamma 1 *ᵥ (gamma 0 *ᵥ v)) 3 = -(gamma 0 *ᵥ (gamma 1 *ᵥ v)) 3
    rw [c3,d3,a0,b0]; ring

theorem anticomm31 (v:Fin 4→ℂ) :
    gamma 1 *ᵥ (gamma 3 *ᵥ v) = -(gamma 3 *ᵥ (gamma 1 *ᵥ v)) := by
  obtain ⟨a0,a1,a2,a3⟩:=gamma3a v
  obtain ⟨b0,b1,b2,b3⟩:=gamma1a v
  obtain ⟨c0,c1,c2,c3⟩:=gamma1a (gamma 3 *ᵥ v)
  obtain ⟨d0,d1,d2,d3⟩:=gamma3a (gamma 1 *ᵥ v)
  funext x; fin_cases x
  · change (gamma 1 *ᵥ (gamma 3 *ᵥ v)) 0 = -(gamma 3 *ᵥ (gamma 1 *ᵥ v)) 0
    rw [c0,d0,a3,b2]
  · change (gamma 1 *ᵥ (gamma 3 *ᵥ v)) 1 = -(gamma 3 *ᵥ (gamma 1 *ᵥ v)) 1
    rw [c1,d1,a2,b3]; ring
  · change (gamma 1 *ᵥ (gamma 3 *ᵥ v)) 2 = -(gamma 3 *ᵥ (gamma 1 *ᵥ v)) 2
    rw [c2,d2,a1,b0]; ring
  · change (gamma 1 *ᵥ (gamma 3 *ᵥ v)) 3 = -(gamma 3 *ᵥ (gamma 1 *ᵥ v)) 3
    rw [c3,d3,a0,b1]

theorem rawF_eq (v:Fin 4→ℂ) : rawF v = Faction v := by
  funext x
  unfold rawF
  simp only [Fin.sum_univ_four]
  change
    ((1*0-1*0)*(gamma 0 *ᵥ (gamma 0 *ᵥ v)) x +
      (1*1-0*0)*(gamma 0 *ᵥ (gamma 1 *ᵥ v)) x +
      (1*0-0*0)*(gamma 0 *ᵥ (gamma 2 *ᵥ v)) x +
      (1*0-I*0)*(gamma 0 *ᵥ (gamma 3 *ᵥ v)) x)+
    ((0*0-1*1)*(gamma 1 *ᵥ (gamma 0 *ᵥ v)) x +
      (0*1-0*1)*(gamma 1 *ᵥ (gamma 1 *ᵥ v)) x +
      (0*0-0*1)*(gamma 1 *ᵥ (gamma 2 *ᵥ v)) x +
      (0*0-I*1)*(gamma 1 *ᵥ (gamma 3 *ᵥ v)) x)+
    ((0*0-1*0)*(gamma 2 *ᵥ (gamma 0 *ᵥ v)) x +
      (0*1-0*0)*(gamma 2 *ᵥ (gamma 1 *ᵥ v)) x +
      (0*0-0*0)*(gamma 2 *ᵥ (gamma 2 *ᵥ v)) x +
      (0*0-I*0)*(gamma 2 *ᵥ (gamma 3 *ᵥ v)) x)+
    ((I*0-1*0)*(gamma 3 *ᵥ (gamma 0 *ᵥ v)) x +
      (I*1-0*0)*(gamma 3 *ᵥ (gamma 1 *ᵥ v)) x +
      (I*0-0*0)*(gamma 3 *ᵥ (gamma 2 *ᵥ v)) x +
      (I*0-I*0)*(gamma 3 *ᵥ (gamma 3 *ᵥ v)) x) = _
  rw [anticomm01,anticomm31]
  simp only [Pi.neg_apply,Faction]
  ring

def rawTotal (v:Fin 4→ℂ):Fin 4→ℂ:=fun x=>∑ μ,(p μ+q μ)*(gamma μ *ᵥ v) x

theorem rawTotal_eq (v:Fin 4→ℂ):rawTotal v=totalAction v:=by
  funext x
  rw [rawTotal,Fin.sum_univ_four]
  change (1+(-1))*(gamma 0 *ᵥ v) x+(0+0)*(gamma 1 *ᵥ v) x+
    (0+0)*(gamma 2 *ᵥ v) x+(I+I)*(gamma 3 *ᵥ v) x=2*I*(gamma 3 *ᵥ v) x
  ring

theorem actualRawDivergence :
    rawF (rawTotal u)=0 ∧ rawTotal (rawF u) 0=(-8):=by
  rw [rawTotal_eq,rawF_eq,rawF_eq,rawTotal_eq]
  exact referenceDivergence

#print axioms gammaPolar
#print axioms nonzeroCurrentPolar
#print axioms polarizations
#print axioms gammaDiracPolar
#print axioms gamma0a
#print axioms gamma1a
#print axioms gamma3a
#print axioms Faction_components
#print axioms referenceDivergence
#print axioms anticomm01
#print axioms anticomm31
#print axioms rawF_eq
#print axioms rawTotal_eq
#print axioms actualRawDivergence
end Paper.FreeWardReference851
