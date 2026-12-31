import ChargeLimit.ReflectionMatrix

/-! Extension to all Schwartz letters. The simultaneous cutoff
uses joint sequential continuity of the decoded moments. No
positivity or adjoint hypothesis on the boundary is required. -/
noncomputable section
open Paper Filter
open scoped Topology ComplexOrder
namespace ChargeLimit.Reflection
open Physical GNS Ordered Tubes Reconstruction
variable {D : Data} {k : ℕ}

lemma separate_moments (h : Ordered.Regular D) (l : Fin k → Paper.Field) :
    Ordered.Separate (fun f => D.moment (tuple l f)) := by
  intro f i
  obtain ⟨a,b,he⟩ := split_slot l f i
  simp only [he]
  exact h.word_form _ _ _

lemma truncate_moments (h : Ordered.Regular D) (v : Word) :
    Tendsto (fun n => D.moment (truncate n v)) atTop (𝓝 (D.moment v)) := by
  let f := fun i => (v.get i).2
  let l := fun i => (v.get i).1
  have ht := (separate_moments h l).limit (fun n i => cut n (f i)) f
    (fun i => cut_tendsto (f i))
  have he : tuple l f = v := by simp only [tuple,l,f,Prod.mk.eta,List.ofFn_get]
  have hu (n : ℕ) : tuple l (fun i => cut n (f i)) = truncate n v := by
    conv => rhs; rw [← he]
    simp only [tuple,truncate,List.map_ofFn,Function.comp_def]
  simpa only [hu,he] using ht

lemma truncate_entry (h : Ordered.Regular D) (u v : Word) :
    Tendsto (fun n => entry D.moment (truncate n u) (truncate n v)) atTop
      (𝓝 (entry D.moment u v)) := by
  induction u generalizing v with
  | nil => exact truncate_moments h _
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    simp only [truncate,List.map_cons,entry,mirror_cut]
    exact tendsto_finsetSum _ fun i _ => (ih ((i,mirror f)::v)).const_mul _

theorem ReflectionPositive.schwartz (hp : ReflectionPositive D) (h : Envelope D) :
    PositiveOn (fun _ => True) (entry D.moment) := by
  intro ι s u a _
  have ht : Tendsto (fun n => form s (fun i => truncate n (u i)) a (entry D.moment)) atTop
      (𝓝 (form s u a (entry D.moment))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (truncate_entry h.regular (u i) (u j)).const_mul _
  exact ge_of_tendsto ht (Eventually.of_forall fun n =>
    hp.compact h s _ a fun i _ => truncated_compact n (u i))

theorem ReflectionPositive.boundary (hp : ReflectionPositive D) (h : Envelope D) :
    Positive (entry D.moment) := PositiveOn.gns (K:=entry D.moment) (hp.schwartz h)

end ChargeLimit.Reflection
