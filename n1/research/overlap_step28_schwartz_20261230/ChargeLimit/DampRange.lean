import ChargeLimit.ChartGradient

/-! A periodic component depends on at most twelve times the fourth power of the side length, even after wrapping. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {m n : ℕ} {i j k : Index N}

def Near (n : ℕ) (i j : Index N) := ∃ z : Fin 4 → ℤ,
  (∀ a, -(n:ℤ) ≤ z a ∧ z a ≤ n) ∧ ∀ a, j.1.1 a = i.1.1 a + z a

lemma Near.refl (n : ℕ) (i : Index N) : Near n i i :=
  ⟨0,fun _ => by simp,fun _ => by rw [Pi.zero_apply,Int.cast_zero,add_zero]⟩

lemma Near.mono (h : Near m i j) (hle : m ≤ n) : Near n i j := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨z,fun a => by have := hz a; omega,e⟩

lemma Near.add (h : Near m i j) (k' : Near n j k) : Near (m+n) i k := by
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨w,hw,f⟩ := k'
  refine ⟨z+w,fun a => by rw [Pi.add_apply]; have := hz a; have := hw a; omega,fun a => ?_⟩
  rw [Pi.add_apply,Int.cast_add,f a,e a,add_assoc]

abbrev Offsets (n : ℕ) := (Fin 4 → Fin (2*n+1)) × Fin 4 × Fin 3

def shift (i : Index N) (z : Offsets n) : Index N :=
  (((fun a => i.1.1 a + (((z.1 a).val:ℤ) - n:ℤ)),z.2.1),z.2.2)

def cube (i : Index N) (n : ℕ) : Finset (Index N) :=
  Finset.univ.image (shift (n:=n) i)

lemma Near.mem (h : Near n i j) : j ∈ cube i n := by
  obtain ⟨z,hz,e⟩ := h
  let f : Fin 4 → Fin (2*n+1) := fun a => ⟨(z a + n).toNat,by have := hz a; omega⟩
  refine Finset.mem_image.mpr ⟨(f,j.1.2,j.2),Finset.mem_univ _,?_⟩
  refine Prod.ext (Prod.ext (funext fun a => ?_) rfl) rfl
  have he : ((f a).val:ℤ) - n = z a := by simp only [f]; have := hz a; omega
  change i.1.1 a + (((f a).val:ℤ) - n:ℤ) = _
  rw [he,e a]

lemma growth (i : Index N) (n : ℕ) : (cube i n).card ≤ 12 * (2*n+1)^4 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ]
  simp only [Offsets,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  exact le_of_eq (by ring)

end ChargeLimit.Chart
