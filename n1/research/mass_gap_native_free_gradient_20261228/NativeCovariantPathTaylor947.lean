import Mathlib
namespace XuGap.NativeCovariantPathTaylor947
noncomputable section
open scoped BigOperators

variable {R:Type*} [NormedRing R]

/-- Contractive ordered native transport word differs from the identity
by at most the sum of genuine one-edge differences. -/
theorem transport_word_first (L:List R) (δ:ℝ) (_hδ:0≤δ)
    (hU:∀ U∈L,‖U‖≤1) (hD:∀ U∈L,‖U-1‖≤δ) :
    ‖L.prod-1‖≤(L.length:ℝ)*δ := by
  induction L with
  | nil=>simp
  | cons U L ih =>
    have hUL:‖U‖≤1:=hU U (by simp)
    have hDL:=hD U (by simp)
    have h := ih (fun x hx=>hU x (by simp [hx])) (fun x hx=>hD x (by simp [hx]))
    rw [List.prod_cons,List.length_cons,Nat.cast_succ]
    have he : U*L.prod-1=U*(L.prod-1)+(U-1):=by noncomm_ring
    rw [he]
    calc
      _≤‖U*(L.prod-1)‖+‖U-1‖:=norm_add_le _ _
      _≤‖U‖*‖L.prod-1‖+δ:=add_le_add (norm_mul_le _ _) hDL
      _≤1*((L.length:ℝ)*δ)+δ:=add_le_add_right (mul_le_mul hUL h (norm_nonneg _) zero_le_one) _
      _=_:=by ring

/-- Ordered unitary word through its exact first-degree path sum.
All noncommuting second-order products are controlled absolutely by
the square of the actual path length; no logarithm is taken. -/
theorem transport_word_taylor (L:List R) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ U∈L,‖U‖≤1) (hD:∀ U∈L,‖U-1‖≤δ) :
    ‖L.prod-1-(L.map (fun U=>U-1)).sum‖ ≤ (L.length:ℝ)^2*δ^2 := by
  induction L with
  | nil=>simp
  | cons U L ih =>
    have hDL:=hD U (by simp)
    have h1:=transport_word_first L δ hδ (fun x hx=>hU x (by simp [hx])) (fun x hx=>hD x (by simp [hx]))
    have h2:=ih (fun x hx=>hU x (by simp [hx])) (fun x hx=>hD x (by simp [hx]))
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons]
    have he : U*L.prod-1-(U-1+(L.map (fun U=>U-1)).sum)=
        (L.prod-1-(L.map (fun U=>U-1)).sum)+(U-1)*(L.prod-1):=by noncomm_ring
    rw [he]
    calc
      _≤‖L.prod-1-(L.map (fun U=>U-1)).sum‖+‖(U-1)*(L.prod-1)‖:=norm_add_le _ _
      _≤ (L.length:ℝ)^2*δ^2+‖U-1‖*‖L.prod-1‖:=add_le_add h2 (norm_mul_le _ _)
      _≤ (L.length:ℝ)^2*δ^2+δ*((L.length:ℝ)*δ):=add_le_add_left (mul_le_mul hDL h1 (norm_nonneg _) hδ) _
      _≤((L.length:ℝ)+1)^2*δ^2:=by nlinarith [sq_nonneg δ,mul_nonneg (show (0:ℝ)≤L.length by positivity) (sq_nonneg δ)]

/-- First-order tangent approximation on each actual edge, allowing
distinct signed background coefficients along the word. -/
theorem transport_word_tangent (L:List (R×R)) (δ η:ℝ) (hδ:0≤δ)
    (hU:∀ p∈L,‖p.1‖≤1) (hD:∀ p∈L,‖p.1-1‖≤δ)
    (hT:∀ p∈L,‖p.1-1-p.2‖≤η) :
    ‖(L.map Prod.fst).prod-1-(L.map Prod.snd).sum‖≤
      (L.length:ℝ)^2*δ^2+(L.length:ℝ)*η := by
  have h1:=transport_word_taylor (L.map Prod.fst) δ hδ
    (fun U hU'=>by obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hU'; exact hU p hp)
    (fun U hU'=>by obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hU'; exact hD p hp)
  rw [List.length_map,List.map_map] at h1
  have h2 : ‖(L.map (fun p=>p.1-1)).sum-(L.map Prod.snd).sum‖≤(L.length:ℝ)*η := by
    clear h1 hU hD
    induction L with
    | nil=>simp
    | cons p L ih=>
      have hh:=ih (fun q hq=>hT q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      have he : p.1-1+(L.map (fun p=>p.1-1)).sum-(p.2+(L.map Prod.snd).sum)=
          (p.1-1-p.2)+((L.map (fun p=>p.1-1)).sum-(L.map Prod.snd).sum):=by abel
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add (hT p (by simp)) hh).trans_eq (by ring))
  have he : (L.map Prod.fst).prod-1-(L.map Prod.snd).sum=
      ((L.map Prod.fst).prod-1-(L.map (fun p=>p.1-1)).sum)+
      ((L.map (fun p=>p.1-1)).sum-(L.map Prod.snd).sum):=by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)
end
end XuGap.NativeCovariantPathTaylor947
#print axioms XuGap.NativeCovariantPathTaylor947.transport_word_first
#print axioms XuGap.NativeCovariantPathTaylor947.transport_word_taylor
#print axioms XuGap.NativeCovariantPathTaylor947.transport_word_tangent
