import TargetShortDistance.Profile

/-! Integrability for ordered test products and the exact value of a word given by a finite family. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {R : ℝ} {f : Fin m → Test}

def box (f : Fin m → Test) : Set (Fin m → Space) := Set.univ.pi fun i => tsupport (f i)

theorem Layout.injective (h : Layout R f) {x : Fin m → Space} (hx : x ∈ box f) :
    Function.Injective x := by
  have e {i k : Fin m} (hik : i < k) : x k 3 < x i 3 :=
    (h.sep i k hik).2.2 _ (hx i (Set.mem_univ i)) _ (hx k (Set.mem_univ k))
  intro i k he
  rcases lt_trichotomy i k with lt|eq|gt
  · exact False.elim ((e lt).ne (congrArg (fun z : Space => z 3) he.symm))
  · exact eq
  · exact False.elim ((e gt).ne (congrArg (fun z : Space => z 3) he))

def kernel (G : Points V) (f : Fin m → Test) (v : Fin m → V) (x : Fin m → Space) : ℂ :=
  (∏ i, f i (x i)) * G m x v

theorem Layout.integrable (h : Layout R f)
    (sm : ∀ k v, ContinuousOn (fun x => G k x v) {x | Function.Injective x})
    (v : Fin m → V) : Integrable (kernel G f v) := by
  have hc : IsCompact (box f) := isCompact_univ_pi h.compact
  have hw : Continuous (fun x : Fin m → Space => ∏ i, f i (x i)) :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  have hk : ContinuousOn (kernel G f v) (box f) :=
    hw.continuousOn.mul ((sm m v).mono fun _ hx => h.injective hx)
  apply (hk.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
  intro x hx
  have hn : ∃ i, f i (x i) = 0 := by
    by_contra! he
    exact hx fun i _ => subset_tsupport _ (he i)
  obtain ⟨i,hi⟩ := hn
  rw [kernel,Finset.prod_eq_zero (Finset.mem_univ i) hi,zero_mul]

/-- Length transport as in TargetReconstruction.Reconstruction.AxiomsWords. -/
private theorem value_length (G : Points V) (w : Word V) (e : m = w.length) :
    value G w = ∫ x : Fin m → Space, (∏ i, (w.get (Fin.cast e i)).2 (x i)) *
      G m x fun i => (w.get (Fin.cast e i)).1 := by
  subst m
  rfl

theorem value_word (G : Points V) (v : Fin m → V) (f : Fin m → Test) :
    value G (word v f) = ∫ x, kernel G f v x := by
  rw [value_length G _ (show m = (word v f).length by simp [word])]
  apply integral_congr_ae
  filter_upwards with x
  simp only [word,List.get_eq_getElem,List.getElem_ofFn,Fin.val_cast,kernel]

end
end TargetReconstruction.ShortTest
