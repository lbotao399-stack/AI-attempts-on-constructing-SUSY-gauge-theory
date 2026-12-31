import ChargeLimit.AxialFrame
import ChargeLimit.PartialImages

/-! Pure bilinear words have even fermionic grade. Their adjoints
are pure bilinear words of the same length. The aggregate selection
rule therefore gives a parity orthogonality after projection. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered
variable {u v : Word}

lemma Bilinears.append (hu : Bilinears u) (hv : Bilinears v) : Bilinears (u ++ v) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hu x) (hv x)

lemma Bilinears.reverse (T : QuantumTheory) (hu : Bilinears u) :
    grade u = false ∧ ∃ w : Word, Bilinears w ∧ w.length = u.length ∧
      reverseProduct T u = product T w := by
  induction u with
  | nil => exact ⟨rfl,[],by simp [Bilinears],rfl,rfl⟩
  | cons x u ih =>
    obtain ⟨hg,w,hw,hn,he⟩ := ih (fun e h => hu e (List.mem_cons_of_mem _ h))
    rcases x with ⟨l,f⟩
    have hl := hu (l,f) List.mem_cons_self
    cases l with
    | strength => simp [Paper.Field.fermionic] at hl
    | bilinear b =>
      refine ⟨by simp [Physical.grade,parity,hg],w ++ [(.bilinear (!b),mirror f)],
        hw.append ?_,by simp [hn],?_⟩
      · intro e he'
        simp only [List.mem_singleton] at he'
        simp [he',Paper.Field.fermionic]
      simp [reverseProduct,he,product_append,product,bilinear_dagger]

end ChargeLimit.GNS

namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T) {u v : Word} {c : T.H}

lemma projected_orthogonal (v : Word) (h : ∀ a : X,
    ⟪c,(translations W).U a (vec (kinBase W) v)⟫_ℂ = 0) :
    ⟪project W c,projectedWord W v⟫_ℂ = 0 := by
  have ht := (translations W).two_coefficients (vec (kinBase W) v) 0 c 0 0
    (a:=far) (fun b => Eventually.of_forall fun t => by rw [h,zero_mul])
  rw [zero_mul] at ht
  exact ((translations W).P_inner c _).trans ht

lemma even_odd_zero (hz : AxialZeros (vacuumNumber (kinBase W)))
    (hu : Bilinears u) (he : Even u.length) (hv : OddProduct v) :
    ⟪projectedWord W u,projectedWord W v⟫_ℂ = 0 := by
  obtain ⟨_,w,hw,hn,hd⟩ := hu.reverse T
  apply projected_orthogonal
  intro a
  have ht := Realization.move (kinBase W) a 1 (ket v)
  rw [motion_shift,evaluation_ket,evaluation_ket] at ht
  change ⟪(vec (kinBase W) u:T.H),T.poincare a 1 (vec (kinBase W) v)⟫_ℂ = 0
  rw [← ht,vec,(product_adj (kinBase W) u).symm _ _,hd]
  have ho : Odd (joined a w v).length := by
    simpa only [joined,shiftWord,List.length_append,List.length_map,hn] using he.add_odd hv.2
  have hh := hz _ ⟨hw.joined hv.1 a,ho⟩
  rw [vacuumNumber,vec,joined,product_append] at hh
  exact hh

lemma odd_image_zero (hz : AxialZeros (vacuumNumber (kinBase W)))
    {y w : Word} (hy : OddProduct y) (hu : OddProduct u) (hw : OddProduct w)
    (hc : Image (product T u) (projectedWord W y) c) :
    ⟪project W c,projectedWord W w⟫_ℂ = 0 := by
  apply projected_orthogonal
  intro a
  have ht := Realization.move (kinBase W) a 1 (ket w)
  rw [motion_shift,evaluation_ket,evaluation_ket] at ht
  change ⟪c,T.poincare a 1 (vec (kinBase W) w)⟫_ℂ = 0
  rw [← ht,hc]
  have hh := even_odd_zero W hz (hu.1.joined hw.1 a)
    (by simpa only [joined,shiftWord,List.length_append,List.length_map] using hu.2.add_odd hw.2) hy
  rw [projectedWord,project,(translations W).P_inner,vec,joined,product_append] at hh
  exact inner_eq_zero_symm.mp hh

end ChargeLimit.Vacua
