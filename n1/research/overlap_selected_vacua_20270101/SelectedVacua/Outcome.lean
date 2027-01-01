import MagneticVacuum.Sector

/-! An assertion at the specified selection, before any mass gap argument. One common complex number applies to almost every vacuum. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

variable {tr : Trajectory} {R : Renormalization tr} {s : Selection R} {v : Vacua}
variable {P : Programme} {X : Xi.Auxiliary P} {ξ : ℂ} {T : Theory}

def MeasuredSquare (T : Theory) (ξ : ℂ) : Prop :=
  ∃ z : ℂ, z ^ 2 = ξ ∧ ∀ f : Test,
    ⟪(T.Ω : T.H), (T.field T.φ f T.Ω : T.H)⟫_ℂ = z * ∫ x, f x

def Constructed (R : Renormalization tr) (v : Vacua) (ξ : ℂ) : Prop :=
  IsLatticeLimit R v ∧ ξ ≠ 0 ∧ ∀ᵐ a ∂v.μ, SYM (v.T a) ∧ NoNumber (v.T a) ∧ MeasuredSquare (v.T a) ξ

def Readout (S : Schwinger) (v : Vacua) : Prop :=
  ∀ k (V : Fin k → Label) (f : Fin k → Test), TimeOrdered f →
    S k V f = ∫ a, v.corr a V f ∂v.μ

def Resolved (s : Selection R) : Prop :=
  ∃ (v : Vacua) (ξ : ℂ), Constructed (R.sub s.p s.c s.hp s.hc) v ξ ∧ Readout s.S v

theorem recorded (s : Selection R) (h : IsLatticeLimit (R.sub s.p s.c s.hp s.hc) v) :
    Readout s.S v := by
  obtain ⟨b,f⟩ := s.limit
  obtain ⟨a,g⟩ := h.converges
  intro k V y e
  obtain ⟨d,t⟩ := f k V y e
  obtain ⟨d',_,t'⟩ := g k V y e
  have eq : (fun i => b i k V y) =ᶠ[atTop] (fun i => a i k V y) :=
    (d.and d').mono fun _ w => tendsto_nhds_unique w.1 w.2
  exact tendsto_nhds_unique (t.congr' eq) t'

theorem square (l : LabelClauses T) (o : Operators T) (u : VacuumUnique T)
    (S : T.ShortDistance 6 6) (r : LatticeGap.RingAt T S ξ) : MeasuredSquare T ξ := by
  obtain ⟨v,h,_⟩ := GoT.VS.vacuumValue (GoT.VS.pre l o u)
  exact ⟨v T.φ,GoT.VS.value_squared (GoT.VS.pre l o u) S ξ r _ (h T.φ),h T.φ⟩

end SelectedVacua

#print axioms SelectedVacua.recorded
#print axioms SelectedVacua.square
