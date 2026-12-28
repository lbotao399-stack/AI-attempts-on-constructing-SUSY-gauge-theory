import LocalBounds.ChiralCommute
import LocalBounds.ColumnSlope
import LocalBounds.CartanWords
import LocalBounds.OrbitLadder
/-! From a scalar in the range of the second barred charge, first
select bidegree (0,1), then remove all nontrivial undotted strings
without changing the charge image or the right weight. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable (poly : tensorOrbits A) {b : V}

theorem Compose.column_bidegree (c : chargeColumns M A) (fixed : ∀ r, A r b = b)
    (pre : M.bar 1 x = b) :
    ∃ y, M.bar 1 y = b ∧ rightH poly y = y ∧ rightH (flip_orbit poly) y = 0 := by
  have rb : rightH poly b = 0 := fixed_slope poly curve_h_tangent fixed
  have lb : rightH (flip_orbit poly) b = 0 :=
    fixed_slope (flip_orbit poly) curve_h_tangent (fun r => fixed (flipSpin r))
  obtain ⟨y,py,hy⟩ := select_weight poly 1 (fun y => M.bar 1 y = b) (by
    intro y t ht ne
    have e := h_column poly c y
    rw [ht,rb] at e
    have p := sub_eq_zero.mp e.symm
    rw [map_smul,map_sub,map_smul,ht,p,show b - t • b = (1-t) • b by rw [sub_smul,one_smul],inv_smul_smul₀ (sub_ne_zero.mpr ne.symm)]
    ) pre
  rw [one_smul] at hy
  obtain ⟨z,⟨pz,hz⟩,lz⟩ := select_weight (flip_orbit poly) 0
    (fun z => M.bar 1 z = b ∧ rightH poly z = z) (by
      intro z t hz ne
      have e : M.bar 1 (rightH (flip_orbit poly) z) = 0 := by
        rw [rightH,← flip_column poly c curve_h_tangent,hz.1]
        exact lb
      have he : rightH poly (rightH (flip_orbit poly) z) =
          rightH (flip_orbit poly) (rightH poly z) := commute_left_h poly curve_h_tangent z
      constructor
      · rw [map_smul,map_sub,e,map_smul,hz.1,show (0:V) - t • b = ((0:ℂ)-t) • b by rw [sub_smul,zero_smul],
          inv_smul_smul₀ (sub_ne_zero.mpr ne.symm)]
      · rw [map_smul,map_sub,he,hz.2,map_smul,hz.2]) (x := y) ⟨py,hy⟩
  rw [zero_smul] at lz
  exact ⟨z,pz,hz,lz⟩

theorem Compose.intertwine_powers {L G : Module.End ℂ V}
    (h : ∀ y, L (G y) = G (L y)) (k : ℕ) (x : V) : L ((G ^ k) x) = (G ^ k) (L x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

theorem Compose.pure_column (c : chargeColumns M A) (fixed : ∀ r, A r b = b)
    (pre : M.bar 1 x = b) :
    ∃ y, M.bar 1 y = b ∧ rightH poly y = y ∧
      rightE (flip_orbit poly) y = 0 ∧ rightF (flip_orbit poly) y = 0 := by
  obtain ⟨y,py,hy,ly⟩ := column_bidegree poly c fixed pre
  let l := flip_orbit poly
  have e : rightE l b = 0 :=
    fixed_slope l curve_e_tangent (fun r => fixed (flipSpin r))
  have qe (z : V) : M.bar 1 (rightE l z) = rightE l (M.bar 1 z) :=
    (flip_column poly c curve_e_tangent z).symm
  have qf (z : V) : M.bar 1 (rightF l z) = rightF l (M.bar 1 z) :=
    (flip_column poly c curve_f_tangent z).symm
  have he (z : V) : rightH poly (rightE l z) = rightE l (rightH poly z) :=
    commute_left_e poly curve_h_tangent z
  have hf (z : V) : rightH poly (rightF l z) = rightF l (rightH poly z) :=
    commute_left_f poly curve_h_tangent z
  have hl : rightH l y = ((0:ℕ):ℂ) • y := by simpa only [Nat.cast_zero,zero_smul] using ly
  obtain ⟨k,last⟩ := raising_ends l hl
  have top : (rightE l ^ (k+1)) y = 0 := by rw [pow_succ',Module.End.mul_apply,last,map_zero]
  clear last ly
  induction k generalizing y with
  | zero =>
    rw [pow_one] at top
    exact ⟨y,py,hy,top,by simpa using ladder_last l hl top⟩
  | succ k ih =>
    obtain ⟨_,_,u,hu,hk⟩ := ladder_peel l hl top
    refine ih (y - u • (rightF l ^ (k+1)) ((rightE l ^ (k+1)) y)) ?_ ?_ ?_ hk
    · rw [map_sub,py,map_smul,intertwine_powers qf,intertwine_powers qe,py,
        pow_succ (rightE l),Module.End.mul_apply,e,map_zero,map_zero,smul_zero,sub_zero]
    · rw [map_sub,hy,map_smul,intertwine_powers hf,intertwine_powers he,hy]
    · rw [map_sub,hl,hu,smul_sub]

#print axioms XuGap.Compose.column_bidegree
#print axioms XuGap.Compose.intertwine_powers
#print axioms XuGap.Compose.pure_column
end XuGap
