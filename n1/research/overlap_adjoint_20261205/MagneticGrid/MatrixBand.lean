import PhysicalMatrix

/-!
# Native matrix form of the finite band and separated pair

The field space is the literal Site n × Fin 4 × Fin 3 array with
the counting inner product. The first-coordinate transport is the
adjoint link, with the P seam absorbed at the crossing. There is no
antiperiodic spin factor on P.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op advance Config)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure

variable {n : ℕ}

theorem physicalPlus_iff (v : Fields n) :
    v ∈ physicalPlus n ↔ ∀ x j, v x j 2 = 0 ∧ v x j 3 = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ x j
    rw [embedPlus_apply]
    exact ⟨rfl,rfl⟩
  · intro h
    let u : Grid (Site n) FiberPlus := asSite.symm fun x => asSite.symm fun j =>
      !₂[v x j 0,v x j 1]
    refine ⟨u,?_⟩
    apply PiLp.ext
    intro x
    apply PiLp.ext
    intro j
    rw [embedPlus_apply]
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact (h x j).1.symm
    · exact (h x j).2.symm

theorem pair_plus (u : Fields n) (h : u ∈ physicalPlus n) :
    gridJ physicalJ u ∈ physicalPlus n := by
  rw [physicalPlus_iff] at h ⊢
  intro x j
  simp [gridJ_apply,physicalJ_apply,(h x j).1,(h x j).2]

theorem pair_zero (n : ℕ) : gridJ physicalJ (0 : Fields n) = 0 := by
  apply PiLp.ext
  intro x
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [gridJ_apply,physicalJ_apply]

def occupied (M : Op n) : Submodule ℂ (Fields n) := LinearMap.range (onFields M)
def missing (M : Op n) : Submodule ℂ (Fields n) := (occupied M)ᗮ ⊓ physicalPlus n

theorem missing_iff (M : Op n)
    (proj : ∀ u, ((occupied M).orthogonalProjection u : Fields n) = onFields M u)
    (v : Fields n) : v ∈ missing M ↔ onFields M v = 0 ∧ v ∈ physicalPlus n := by
  rw [missing,mem_inf,←proj,←orthogonalProjection_eq_zero_iff]
  simp only [Submodule.coe_eq_zero]

theorem zero_pair (M : Op n)
    (proj : ∀ u, ((occupied M).orthogonalProjection u : Fields n) = onFields M u)
    (comm : ∀ u, onFields M (gridJ physicalJ u) = gridJ physicalJ (onFields M u))
    (v : Fields n) (hv : v ∈ missing M) : gridJ physicalJ v ∈ missing M := by
  rw [missing_iff M proj] at hv ⊢
  exact ⟨by rw [comm,hv.1,pair_zero],pair_plus v hv.2⟩

theorem occupied_complement_norm (M : Op n)
    (proj : ∀ u, ((occupied M).orthogonalProjection u : Fields n) = onFields M u)
    (v : Fields n) :
    ‖(occupied M)ᗮ.orthogonalProjection v‖ = ‖v - onFields M v‖ := by
  rw [orthogonalProjection_orthogonal,← proj]
  rfl

variable [NeZero n]

def bondEnergy (U : Config n) (u : Fields n) : ℝ :=
  ∑ i, ‖linkRead (U (i,0)) (u (advance i 0)) - u i‖^2

theorem matrix_band_pair (M F : Op n) (U : Config n)
    (Mself : Mᴴ = M) (Msq : M*M=M)
    (proj : ∀ u, ((occupied F).orthogonalProjection u : Fields n) = onFields F u)
    (comm : ∀ u, onFields F (gridJ physicalJ u) = gridJ physicalJ (onFields F u))
    (A B : Submodule ℂ (Fields n)) (plus : A ≤ physicalPlus n) (minus : B ≤ (physicalPlus n)ᗮ)
    (six : finrank ℂ A = 6) (two : finrank ℂ B = 2)
    {c ε : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ 1/2) (sep : 2*ε < c)
    (hp : ∀ u ∈ Aᗮ ⊓ physicalPlus n, c * ‖u‖ ≤ ‖onFields M u‖)
    (hm : ∀ u ∈ Bᗮ ⊓ (physicalPlus n)ᗮ, c * ‖u‖ ≤ ‖u - onFields M u‖)
    (lp : ∀ u ∈ A, ‖onFields M u‖ ≤ ε * ‖u‖)
    (lm : ∀ u ∈ B, ‖u - onFields M u‖ ≤ ε * ‖u‖)
    (near : ∀ u : Fields n, u ≠ 0 → ‖onFields M u - onFields F u‖ < ‖u‖)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (lift : ∀ u ∈ (physicalPlus n)ᗮ, δ * ‖u‖ ≤ ‖u - onFields F u‖)
    {C : ℝ} (hC : 0 < C)
    (grad : ∀ u ∈ physicalPlus n, onFields F u = 0 → (n:ℝ)^2 * bondEnergy U u ≤ C^2 * ‖u‖^2)
    {k K : ℕ} (side : n = 4*k*K) (scale : 6*C ≤ K) :
    finrank ℂ (occupied F) + 4 = 6*n^4 ∧ finrank ℂ (missing F) = 4 ∧
    Function.Injective (plusRead (physicalPlus n) (occupied F)) ∧
    LinearMap.range (plusRead (physicalPlus n) (occupied F)) = (missing F)ᗮ ⊓ physicalPlus n ∧
    (∀ u ∈ (missing F)ᗮ ⊓ physicalPlus n, δ/2 * ‖u‖ ≤ ‖onFields F u‖) ∧
    measuredPair (missing F) physicalJ K := by
  have pM : ∀ u, ((occupied M).orthogonalProjection u : Fields n) = onFields M u :=
    onFields_projection M Mself Msq
  have nm (u : Fields n) : ‖(occupied M).orthogonalProjection u‖ = ‖onFields M u‖ := by
    rw [← pM]; rfl
  have r := finite_band_pair (physicalPlus n) (occupied M) (occupied F) A B plus minus six two
    hε hs sep
    (fun u h => by rw [nm]; exact hp u h)
    (fun u h => by rw [occupied_complement_norm M pM]; exact hm u h)
    (fun u h => by rw [nm]; exact lp u h)
    (fun u h => by rw [occupied_complement_norm M pM]; exact lm u h)
    (fun u h => by rw [pM,proj]; exact near u h) hd hd'
    (fun u h => by rw [occupied_complement_norm F proj]; exact lift u h)
    (fun i => linkRead (U (i,0))) (fun _ => linkRead_isometric _) hC
    (fun u h => by
      obtain ⟨hz,hp'⟩ := (missing_iff F proj u).mp h
      exact grad u hp' hz)
    side scale physicalJ physicalJ_anti physicalJ_square (zero_pair F proj comm)
  obtain ⟨a,b,d,e,f,g⟩ := r
  rw [physicalPlus_rank] at a
  refine ⟨a,b,d,e,?_,g⟩
  intro u hu
  rw [←proj]
  exact f u hu

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.physicalPlus_iff
#print axioms XuGap.MagneticGrid.pair_plus
#print axioms XuGap.MagneticGrid.pair_zero
#print axioms XuGap.MagneticGrid.missing_iff
#print axioms XuGap.MagneticGrid.zero_pair
#print axioms XuGap.MagneticGrid.occupied_complement_norm
#print axioms XuGap.MagneticGrid.matrix_band_pair
