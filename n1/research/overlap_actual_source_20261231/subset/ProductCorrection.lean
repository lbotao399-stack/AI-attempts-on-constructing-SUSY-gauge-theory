import ProductWords

/-! Exact same-canonical-kernel correction on product-profile words.
This consumer keeps explicit the product-reflection/tensor evaluation binding
and the physical exp(D) convolution. It does not assume (9) as a premise.
For arbitrary genuinely joint tests the corresponding diagonal distribution
contraction and continuity/representation independence are separate work. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Product
open Step18.Canonical
open Step17Prep.Subset

variable {X Y : Type}

def pairForm (K : X → X → ℂ) (f g : X →₀ ℂ) : ℂ :=
  f.sum fun x c => g.sum fun y d => star c * K x y * d

lemma pairForm_domain (K : Y → Y → ℂ) (j : X → Y) (f g : X →₀ ℂ) :
    pairForm K (Finsupp.mapDomain j f) (Finsupp.mapDomain j g) =
      pairForm (fun x y => K (j x) (j y)) f g := by
  unfold pairForm
  rw [Finsupp.sum_mapDomain_index]
  · apply Finsupp.sum_congr
    intro x hx
    rw [Finsupp.sum_mapDomain_index]
    · intro; simp
    · intros; rw [mul_add]
  · intro; simp
  · intro x a b
    simp only [star_add,add_mul,Finsupp.sum_add]

/-- Forgetting halfword membership preserves every positional correction term.
This also checks that any duplicate retained canonical profiles are merged only
after counting the positions. -/
theorem forgetCorrection {axis : Fin 4} {u : ℝ} (E : List Letter → ℂ)
    (w : Half axis u) :
    Finsupp.mapDomain (fun v : HalfWord axis u => v.val) (canonicalCorrection E w) =
      Finsupp.mapDomain toWord (correction grade E w.val) := by
  unfold canonicalCorrection correction
  change (Finsupp.mapDomain.addMonoidHom (fun v : HalfWord axis u => v.val)) _ =
    (Finsupp.mapDomain.addMonoidHom toWord) _
  rw [map_list_sum, map_list_sum]
  simp only [List.map_map,Function.comp_def, Finsupp.mapDomain.addMonoidHom_apply,Finsupp.mapDomain_single]
  change (((splits grade w.val).attach).map (fun p =>
    Finsupp.single (toWord p.val.kept) (p.val.sign * E p.val.removed))).sum = _
  exact congrArg List.sum (List.attach_map_val (l := splits grade w.val)
    (f := fun p => Finsupp.single (toWord p.kept) (p.sign*E p.removed)))

/-- A product evaluation identity for the *explicit* sourceGram and *explicit*
reflected product list. This is not a corrected/source positivity hypothesis;
it is the remaining reindexing/concatenation adapter between dependent joint
profiles and lists. Its finite spin label-row part is already checked. -/
def ProductReflectionBinding (S : Hierarchy) (axis : Fin 4) (u : ℝ) : Prop :=
  ∀ w v : List Letter,
    sourceGram S actualJointTensor targetLabelReflection axis u (toWord w) (toWord v) =
      wordEval S (reflectList (reflectLetter axis u) w ++ v)

/-- Product source correction, on the same source functional before and after
scalar averaging. `E` is the supplied actual exp(D) coefficient, not a free
PSD matrix or an operator contraction. -/
def ProductScalarConvolution (S S' : Hierarchy) (E : List Letter → ℂ) : Prop :=
  ∀ w, wordEval S' w = correctedValue grade E (wordEval S) w

/-- The positional calculation yields the exact canonical reflected congruence
on the product-profile carrier once the original and corrected product
reflection bindings and actual scalar data are supplied. -/
theorem canonicalProductHid (S S' : Hierarchy) (axis : Fin 4) (u : ℝ)
    (E : List Letter → ℂ) (w v : Half axis u)
    (hraw : ProductReflectionBinding S axis u)
    (hnew : ProductReflectionBinding S' axis u)
    (hconv : ProductScalarConvolution S S' E)
    (evenE : ∀ z, E z ≠ 0 → Even (oddCount grade z))
    (reflectE : ∀ z, E (reflectList (reflectLetter axis u) z) = star (E z))
    (factorE : ∀ p q : List Letter,
      p.Sublist (reflectList (reflectLetter axis u) w.val) → q.Sublist v.val → E (p++q) = E p * E q) :
    halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v) =
      pairForm (halfGram S actualJointTensor targetLabelReflection axis u)
        (canonicalCorrection E w) (canonicalCorrection E v) := by
  change sourceGram S' actualJointTensor targetLabelReflection axis u (toWord w.val) (toWord v.val) = _
  rw [hnew,hconv,corrected_reflected_pair grade _ (reflectLetter_grade axis u) E (wordEval S)
    _ _ evenE reflectE factorE]
  let K := sourceGram S actualJointTensor targetLabelReflection axis u
  have he : pairForm (halfGram S actualJointTensor targetLabelReflection axis u)
        (canonicalCorrection E w) (canonicalCorrection E v) =
      pairForm K (Finsupp.mapDomain toWord (correction grade E w.val))
        (Finsupp.mapDomain toWord (correction grade E v.val)) := by
    rw [← forgetCorrection E w, ← forgetCorrection E v, pairForm_domain]
    rfl
  rw [he,pairForm_domain]
  unfold Step18Prep.correctedKernel pairForm
  apply Finsupp.sum_congr
  intro x hx
  apply Finsupp.sum_congr
  intro y hy
  change star ((correction grade E w.val) x) * wordKernel (reflectLetter axis u) (wordEval S) x y * _ =
    star ((correction grade E w.val) x) * K (toWord x) (toWord y) * _
  rw [show K (toWord x) (toWord y) = wordKernel (reflectLetter axis u) (wordEval S) x y from hraw x y]

/-- The product-word correction fixes the existing canonical vacuum, rather
than imposing a new normalization on the correction. -/
theorem canonicalProductHA (axis : Fin 4) (u : ℝ) (E : List Letter → ℂ) (hunit : E [] = 1) :
    canonicalCorrection E (empty axis u) = Finsupp.single (emptyHalfWord axis u) 1 :=
  canonicalCorrection_empty E hunit

#print axioms pairForm_domain
#print axioms forgetCorrection
#print axioms canonicalProductHid
#print axioms canonicalProductHA
end Step17Prep.Product
