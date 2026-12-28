import XuGap.ActualNativeAxisOrder
namespace XuGap.ActualNativeOrderAverage
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeAxisOrder

variable {A:Type*} [NormedRing A] [NormedAlgebra ℂ A]

def avgOrders (f:AxisOrder→A):A:=(1/24:ℂ) • ∑ σ:AxisOrder,f σ

theorem order_count:Fintype.card AxisOrder=24:=by norm_num [AxisOrder,Fintype.card_perm]

theorem avgOrders_const (a:A):avgOrders (fun _=>a)=a:=by
  unfold avgOrders
  rw [Finset.sum_const,Finset.card_univ,order_count,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num

theorem avgOrders_sub (f g:AxisOrder→A):avgOrders (fun σ=>f σ-g σ)=avgOrders f-avgOrders g:=by
  simp [avgOrders,Finset.sum_sub_distrib,smul_sub]

theorem avgOrders_mul_right (f:AxisOrder→A) (a:A):avgOrders (fun σ=>f σ*a)=avgOrders f*a:=by
  unfold avgOrders
  rw [←Finset.sum_mul,smul_mul_assoc]

theorem avgOrders_mul_left (f:AxisOrder→A) (a:A):avgOrders (fun σ=>a*f σ)=a*avgOrders f:=by
  unfold avgOrders
  rw [←Finset.mul_sum,mul_smul_comm]

theorem avgOrders_norm (f:AxisOrder→A) (C:ℝ) (_hC:0≤C) (h:∀ σ,‖f σ‖≤C):‖avgOrders f‖≤C:=by
  unfold avgOrders
  have hn:‖(1/24:ℂ)‖=1/24:=by norm_num [Complex.norm_div]
  calc
    _≤‖(1/24:ℂ)‖*‖∑ σ:AxisOrder,f σ‖:=norm_smul_le _ _
    _≤(1/24:ℝ)*(∑ σ:AxisOrder,‖f σ‖):=by rw [hn];exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _≤(1/24:ℝ)*(∑ _σ:AxisOrder,C):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _=>h σ)) (by norm_num)
    _=C:=by simp [order_count]

theorem avgOrders_reindex (f:AxisOrder→A) (e:AxisOrder≃AxisOrder):
    avgOrders (fun σ=>f (e σ))=avgOrders f:=by
  unfold avgOrders
  rw [Equiv.sum_comp e f]

variable [StarRing A] [StarModule ℂ A]
theorem avgOrders_star (f:AxisOrder→A):star (avgOrders f)=avgOrders (fun σ=>star (f σ)):=by
  unfold avgOrders
  rw [star_smul,star_sum]
  congr 1
  norm_num [Complex.star_def]

end
end XuGap.ActualNativeOrderAverage
#print axioms XuGap.ActualNativeOrderAverage.order_count
#print axioms XuGap.ActualNativeOrderAverage.avgOrders_const
#print axioms XuGap.ActualNativeOrderAverage.avgOrders_sub
#print axioms XuGap.ActualNativeOrderAverage.avgOrders_mul_right
#print axioms XuGap.ActualNativeOrderAverage.avgOrders_mul_left
#print axioms XuGap.ActualNativeOrderAverage.avgOrders_norm
#print axioms XuGap.ActualNativeOrderAverage.avgOrders_reindex
#print axioms XuGap.ActualNativeOrderAverage.avgOrders_star
