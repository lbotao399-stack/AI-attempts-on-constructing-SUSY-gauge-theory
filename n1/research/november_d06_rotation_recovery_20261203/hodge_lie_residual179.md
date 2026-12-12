# R179: the actual Wilson covariant Hodge residual has a nonzero Lie-bracket quadratic part

D06 (Issue #300), evidence PR #303; parent
`3bc0fbff137fcfe8817476c84117c9193e52ffab`, main input
`4e13758411b0e111875feb77b2c05c567aabdb09`.
Use the actual anchored adjoint difference, Wilson curvature and force of
[R178](e14_covariant_hodge178.md). The gauge multiplier forms are periodic
independently of the original spatial-P/temporal-AP fermions.

## 1. Exact oriented cube split

Let `sk M=(M−M*)/2`. For any actual SU(2) face Q or its transported
copy write
```
K=Q−I=4B+sI,   B=sk Q/4,   s=tr(Q)/2−1=−||Q−I||op²/2 .
```
The last equality follows from the conjugate eigenvalues of Q.
For distinct i<j<k let A and A' be the ordered triples
```
A  = (B_ij, T_j B_ik, B_jk),
A' = (T_i B_jk, B_ik, T_k B_ij).
```
Use each triple's actual transported Q and hence its K and s.
By the two path sorts in R178, the products of the three Q factors
are equal. The right linear sum of the B factors minus the left
linear sum is exactly E_ijk, for E=d₂B:
`D_i B_jk−D_j B_ik+D_k B_ij`. Consequently
```
E_br = 2 Σ_(r<s) ([A_r,A_s]−[A'_r,A'_s]),
E_3  = Σ_(r<s) (s_r A_s+s_s A_r − s'_r A'_s−s'_s A'_r)
       + (1/4) sk(K₁K₂K₃−K'₁K'₂K'₃),
E = E_br + E_3.
```
Indeed the right minus left linear part is the **left minus right**
higher-order part; `sk(K_r K_s)=8[A_r,A_s]+4(s_r A_s+s_s A_r)`.
These are algebraic identities on arbitrary fields. Each E_3 monomial
is bounded by a local product of three real plaquette chord norms.

## 2. Exact oriented mixed-hop split

At x, for i≠j, let `H=C_i⁻¹ Q_ij` be the face based at x after
transport backwards in direction i, with C the fundamental covariant
shift. The rooted four-hop loop for H is (+j,−i,−j,+i).
It takes the path (−i,+j) to the path (+j,−i), so
`T_j T_i*=Ad(H)T_i*T_j`. For `Y=T_i*T_j Z`,
```
[D_j,D_i*]Z = 4[T_i*B_ij,Y] + 2s_H Y + K_H Y K_H* .
```
This is the expansion of `HYH*−Y` in `H=I+K_H` and
`K_H=4T_i*B_ij+s_H I`. Terms with i=j vanish identically from
the Hodge commutator.

Define C_br by using only the displayed Lie brackets in
`C_U=Σ ε_j ι_i[D_j,D_i*]`. Then R178's residual has the exact split
```
W₂ = W_br + W₃,   W_br = d₂* E_br − C_br B,
W₃ = d₂* E_3 − (C_U−C_br)B .
```
The coefficient norms in W₃ are bounded by local sums of products
of three actual fundamental chords (with repetition allowed).
Bounded incidence and the arithmetic mean inequality give
`||W₃||₂ ≤ C (Σ_p κ_p⁶)^(1/2)`: bound each triple product by the
average of the three cubes, square the finite stencil sum, and sum
over its translates. No globally weak-field assumption is needed.
For configurations in a common fixed Abelian subgroup all brackets
vanish; the claim is gauge invariant, since the actual bracket
arguments all live in the same rooted fiber.

## 3. Nonzero actual quadratic obstruction

Use a side-four torus and only two nontrivial links per x₃ slice,
U₀(o)=q_a(t), U₁(o)=q_b(t), where o is the three-dimensional origin,
`q_c(t)=(1−t²+2tc)/(1+t²)`, and a,b are orthogonal unit imaginary
quaternions. Set U₃=I and repeat the three-dimensional data in x₃.
At order t, write A=a/2 and B=b/2. The relevant first-order
coefficients of the two-form are B₀₁(o)=A−B, B₀₂(o)=A, B₁₂(o)=B,
and B₀₁(−e₂)=0, B₀₂(−e₂)=−A, B₁₂(−e₂)=−B. Transport at leading
order acts as ordinary shift. At the upper cube o the A and A'
triples of first-order coefficients are (A−B,0,B) and (0,A,0).
At the lower cube −e₂ they are (0,0,−B) and (0,−A,A−B).
Thus the second-order E_br coefficients there are 2[A,B] and
−2[A,B], respectively. The d₂* contribution to component 01 at
o is their lower-minus-upper difference, −4[A,B]. For that
component the j=0,1 summands of C_br with i=0,1 either vanish
from i=j or contract a repeated exterior index in the input
B; for i=2 the input B lies at −e₂+e_j, j=0,1, and has zero
first-order coefficient. Direction 3 contributes zero. Hence
```
W₂,01(o) = −t² [a,b] + O(t³).
```
This rules out a uniform pointwise cubic bound for W₂ without
further structural or tested cancellations. The torus family
has κ=O(|t|), including across the seam.

## 4. Original test and limitations

The split holds before insertion against the genuine R178 dual test
Xi; in the signed pairing it replaces the one term LR W₂ by
LR W_br+LR W₃. No profile, physical scalar source slot, sign,
Pfaffian cofactor, original normalization or boundary convention
is replaced. The R178 regularizing term ρLRB still remains, as
do the genuine contact terms and the separate all-AP marked heat.
Neither nonvanishing before testing nor cubic pointwise control
of W₃ alone gives the signed H4 angular estimate. Exact rational
quaternion fixture: `python3 -I -B check_lie_bracket179.py`.
