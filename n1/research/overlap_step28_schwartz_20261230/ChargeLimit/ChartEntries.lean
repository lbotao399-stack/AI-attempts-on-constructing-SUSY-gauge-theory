import ChargeLimit.ChartSquare

/-! Fine coordinates and the four oriented slots of one Wilson plaquette. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

abbrev Index (N : ℕ+) := Edge (N*2) × Fin 3
abbrev Field (N : ℕ+) := Index N → ℝ

def links (X : Field N) : Tree.Links (N*2) := fun a i x => X ((x,i),a)
def encode (D : Tree.Links (N*2)) : Field N := fun i => D i.2 i.1.2 i.1.1
def field (X : Field N) := Tree.lift (links X) 1

@[simp] lemma links_encode (D : Tree.Links (N*2)) : links (encode D) = D := rfl
@[simp] lemma encode_links (X : Field N) : encode (links X) = X := rfl

lemma field_smul (X : Field N) (t : ℝ) : field (t • X) = Tree.lift (links X) t := by
  funext e
  exact scaled (fun a => X (e,a)) t

@[simp] lemma field_zero : field (0:Field N) = 1 := by
  funext e
  exact link_zero

def slot (p : Face N) : Fin 4 → Edge (N*2) :=
  ![(p.1,p.2.1),(p.1+unitStep p.2.1,p.2.2),(p.1,p.2.2),(p.1+unitStep p.2.2,p.2.1)]

lemma hit (p : Face N) (i : Fin 4) : visits p (slot p i) := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr rfl))

def read (p : Face N) (X : Field N) : Box := fun i a => X (slot p i,a)
def window (p : Face N) (s : ℝ) (X : Field N) : Local := (s,read p X)
def here (p : Face N) (X : Field N) := window p 0 X

lemma loop_eq (p : Face N) (X : Field N) :
    loop (read p X) = Force.loop p (field X) := rfl

lemma read_le (p : Face N) (X : Field N) : ‖read p X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
  exact norm_le_pi_norm X (slot p i,a)

@[simp] lemma here_norm (p : Face N) (X : Field N) :
    ‖here p X‖ = ‖read p X‖ := by simp [here,window,Prod.norm_def]

lemma window_le {X : Field N} (p : Face N) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) :
    ‖window p s X‖ ≤ r :=
  max_le (by rwa [Real.norm_eq_abs]) ((read_le p _).trans hx)

end ChargeLimit.Chart
