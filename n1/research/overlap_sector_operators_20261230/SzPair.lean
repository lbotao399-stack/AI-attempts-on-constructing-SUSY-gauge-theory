import VcEnd

/-!
# Move a fixed local factor to a smooth test and retain the projected ket
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

def Pair (T : Theory) (A : Module.End ℂ T.U.smooth) (v w b : T.U.smooth)
    (F : Filter ι) (X : ι → E4) : Prop :=
  Tendsto (fun i => ⟪(w : T.H),(atPoint T (X i) A v : T.H)⟫_ℂ) F (𝓝 ⟪(w : T.H),(b : T.H)⟫_ℂ)

variable {A D B C : Module.End ℂ T.U.smooth} {v w b : T.U.smooth}

theorem start (s : Seed T) (h : Tendsto (fun i => ‖X i‖) F atTop) (A : Module.End ℂ T.U.smooth)
    (w : T.U.smooth) : Pair T A T.Ω w (proj T (A T.Ω)) F X := by
  unfold Pair
  simp_rw [at_fixed (T := T) (u := T.Ω) s.vacuum_trans]
  exact move_limit T _ _ h

theorem step {v' : T.U.smooth} (p : ∀ᶠ i in F, atPoint T (X i) A v' = B (atPoint T (X i) D v))
    (d : IsAdj B C) (k : Pair T D v (C w) b F X) :
    Pair T A v' w (B b) F X := by
  unfold Pair at *
  rw [d]
  apply k.congr'
  filter_upwards [p] with i r
  rw [r,d]

theorem add_pair {u c : T.U.smooth} (p : Pair T A u w c F X) (q : Pair T A v w b F X) :
    Pair T A (u+v) w (c+b) F X := by
  unfold Pair at *
  simpa only [map_add,Submodule.coe_add,inner_add_right] using p.add q

theorem field_adj (s : Seed T) (V : T.L) (f : Test) :
    IsAdj (T.field V f) (T.field (T.star V) (cj f)) := s.field_star _ _ _ (cj_apply _)

#print axioms SectorLimit.Pair
#print axioms SectorLimit.start
#print axioms SectorLimit.step
#print axioms SectorLimit.add_pair
#print axioms SectorLimit.field_adj
end SectorLimit
