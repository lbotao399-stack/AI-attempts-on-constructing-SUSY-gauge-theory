import CarVacuum

/-!
# Transport of the full many-particle matrix element without expanding an inverse determinant
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {X : Fields n →ₗ[ℂ] Fields n} {f g : State n}

inductive Transported (X : Fields n →ₗ[ℂ] Fields n) : State n → State n → Prop
  | empty : Transported X (vacuum n) (vacuum n)
  | sub {f g u v} : Transported X f g → Transported X u v → Transported X (f-u) (g-v)
  | scale {f g} (c : ℂ) : Transported X f g → Transported X (c • f) (c • g)
  | push {f g} (v : Fields n) : Transported X f g →
      Transported X (insertField (v+X v) f) (insertField v g)

theorem Transported.erase (a : Transported X f g) (v : Fields n) :
    Transported X (eraseField v f) (eraseField (v+LinearMap.adjoint X v) g) := by
  induction a with
  | empty =>
    rw [vacuum_erase,vacuum_erase]
    simpa only [zero_smul] using Transported.scale (0:ℂ) (Transported.empty (n:=n) (X:=X))
  | sub _ _ ih il =>
    rw [map_sub,map_sub]
    exact ih.sub il
  | scale c _ ih =>
    rw [map_smul,map_smul]
    exact ih.scale _
  | @push f g u r ih =>
    have e : ⟪v,u+X u⟫_ℂ = ⟪v+LinearMap.adjoint X v,u⟫_ℂ := by
      rw [inner_add_right,inner_add_left,LinearMap.adjoint_inner_left]
    rw [eq_sub_of_add_eq (field_car v (u+X u) f),
      eq_sub_of_add_eq (field_car (v+LinearMap.adjoint X v) u g),e]
    exact (r.scale _).sub (ih.push u)

theorem Transported.empty_bra (a : Transported X f g) :
    ⟪vacuum n,f⟫_ℂ = ⟪vacuum n,g⟫_ℂ := by
  induction a with
  | empty => rfl
  | sub _ _ ih il => rw [inner_sub_right,inner_sub_right,ih,il]
  | scale c _ ih => rw [inner_smul_right,inner_smul_right,ih]
  | push v _ _ =>
    rw [←erase_adjoint,←erase_adjoint,vacuum_erase,vacuum_erase,inner_zero_left,inner_zero_left]

theorem Transported.bra (a : Transported X f g) (l : List (Fields n))
    (h : ∀ u ∈ l, ∀ v, ⟪u,X v⟫_ℂ = 0) : ⟪filled l,f⟫_ℂ = ⟪filled l,g⟫_ℂ := by
  induction l generalizing f g with
  | nil => exact a.empty_bra
  | cons u l ih =>
    have e : LinearMap.adjoint X u = 0 := by
      apply ext_inner_right ℂ
      intro v
      rw [LinearMap.adjoint_inner_left,h u List.mem_cons_self v,inner_zero_left]
    have b := a.erase u
    rw [e,add_zero] at b
    rw [filled,insert_adjoint,insert_adjoint]
    exact ih b (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem transported_list (a b : List (Fields n)) (e : a = b.map (fun v => v+X v)) :
    Transported X (filled a) (filled b) := by
  subst a
  induction b with
  | nil => exact Transported.empty
  | cons v b ih => exact ih.push v

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Transported.erase
#print axioms XuGap.MagneticGrid.Transported.empty_bra
#print axioms XuGap.MagneticGrid.Transported.bra
#print axioms XuGap.MagneticGrid.transported_list
