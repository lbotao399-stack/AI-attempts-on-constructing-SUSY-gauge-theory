# Exact actual fixed first free occupied compression and paired scalar

Main 45ce40323324dbb3897467e97e394b13cbe824d3. Original Rectangular(1)–(5), Bands(2),(3), actual ScheduleBands(1),(2) and actual special hard-two gauge plus one soft L0 fermion block. This directly proves the genuine fixed-stage auxiliary occupied flat Gram spectral band required by the previous scalar-period and measured-jet source, and gives its exact wave-dependent scalar. It is distinct from a gap for massless D, from an arbitrary nonflat selected Gram, and from the full fitted first source. No T05 score.

## 1. Actual flat alias block and invertibility including the lifted pole

Fix the physical first L0>=3 odd and actual variable m0=J0-1>=1 centered boxes. Hard two acts on gauge only, not on the fermion input lattice. For a centered coarse momentum p, let q_r=(p+2pi r)/L0 on the actual L0^4 MID aliases. In the original spin frame the free Wilson occupied P(q) projects onto the graph X(q)=-i(slashed v_b(q))_-+ over the plus two-spin space, where v_b=sin q/(omega+k) and X*X=|v_b|² I_2. Color is the adjoint identity. At q=0 the original analytic projection is P_-, not this singular graph chart.

The actual smooth column has real scalar coefficients t_r=L0^-1/2 h_{L0}(q_r)^m0 on each alias and is spin blind. Use S0 for this exact fine-to-coarse column in the F_+ and F_- spaces, and X for the direct sum fine graph. The original outgoing free reference H is exactly the projection onto X_H=S0 X S0*, by the actual alias formula. In particular its norm-vector is v_H=L0^-1 sum_r h_{L0}(q_r)^(2m0) v_b(q_r). For a real trial wave z, S_z=e^(z/2) S0, while H remains the original fixed reference. The definite original compression maps are A_F(u)=(u_+, S_z u_-) and A_G(w)=(S_z* w_+, w_-), and the actual first displacement is zero at flat.

For p!=0, use normalized graph bases of ran P, ker H:
```
 U_P = (I, X)^T (I+X*X)^-1/2,
 U_Hperp = (-X_H*, I)^T (I+X_H X_H*)^-1/2.
```
Thus the actual A=[A_F U_P, A_G U_Hperp], in F_+ then G_- rows, is literally
```
 A = [[I, -S_z* X_H*],[S_z X, I]]
     diag((I+X*X)^-1/2, (I+X_H X_H*)^-1/2).
```
Its Schur determinant in the first matrix is det(I+S_z X S_z* X_H*)=det(I+e^z X_H X_H*), positive and nonzero. This proves invertibility for every real z and p!=0; the same algebra works at aliases near zone boundaries.

At lifted p=0 every nonprincipal t_r vanishes exactly by the centered box root identity; principal t_0=L0^-1/2. The fine principal P(0)=P_- and outgoing H(0)=P_-; each nonprincipal fine projection still graphs over its own plus space with positive overlap, since its q_r!=0. The principal fine occupied minus maps to G_- by e^(z/2)t0 and ker H plus maps to principal F_+ by the same nonzero coefficient. All nonprincipal occupied blocks map to their distinct F_+ plus slots with positive plus projection. Thus the entire matrix A is invertible at p=0 as well, without evaluating the singular X(0).

Consequently the actual Hermitian compression Gram Z=AA*=A_F P A_F*+A_G(1-H)A_G* is strictly positive at every real p. Its exact actual entries are continuous analytic functions of p in the appropriate cell alias charts by the original canceled-pole projector and finite filter; alias permutations/unitary phases identify boundary charts and preserve eigenvalues. Compactness yields a common positive spectral band at fixed L0 for z in ANY fixed compact real interval, hence also a uniform smaller complex strip/real interval needed in preceding scalar and stationary-jet arguments. This is the genuine fixed-special physical first Gram, not an assumed invertible arbitrary contour or a massless physical spectral inverse. Constants may depend on L0, m0 and wave interval, not on the actual period. This proof uses the original smooth filter; an arbitrary inconsistent outgoing graph would not suffice.

## 2. Exact paired scalar and wave normalization

Write d(q)=(1+|v_b(q)|²)^-1, d_H(p)=(1+|v_H(p)|²)^-1. Each spin plus space has dimension2 and adjoint color multiplicity3. The normalized graph determinants in the formula above therefore give at p!=0 the exact paired scalar magnitude
```
 lambda_z(p)
 = [product_r d(q_r)^3] d_H(p)^3 [1+e^z |v_H(p)|²]^6
 = [product_r d(q_r)^3] d_H(p)^(-3)
       [(1+e^z |v_H(p)|²)/(1+|v_H(p)|²)]^6.
```
The original paired orientation makes this positive (equivalently lambda=det A in the paired volume order, or sqrt(det AA*)). No extra spin/color factor or square. At p=0 use the explicit block argument: there are six principal fine minus and six coarse plus coordinates, both mapped by e^(z/2)L0^-1/2. Thus
```
 lambda_z(0) = L0^-6 e^(6z) product_{r!=0} d(2pi r/L0)^3.
```
This is also the removable p→0 limit: v_b(q0)=2q0/|q0|²+O(1), while v_H(p)=2p/|p|²+O(1), so d(q0)/d_H(p)→L0^-2. The scalar wave ratio in square brackets tends to e^z. With all actual AP spin periods this p=0 is a lifted analytic value, not a sampled physical zero mode; on finite coarse AP momenta the full paired log scalar is exactly sum_p log lambda_z(p).

At each real p!=0 the true derivative of log lambda_z(p) in the original scalar wave is
```
 6 a/(1+a),          partial_z² log lambda_z(p)=6 a/(1+a)^2,
 a=e^z |v_H(p)|².
```
So |partial_z log lambda|<=6 and |partial_z² log lambda|<=3/2 PER actual output momentum cell, and at lifted zero the derivatives are 6 and 0. These are exact wave derivatives of the compressed paired scalar, not the derivative of the physical Pf or a new multiplicative wave constant. If the original external convention separates an explicit wave scalar, use its own prefactor once according to original Reset; the present equation is precisely the A_F/A_G compression determinant with the wave in the column. For complex z in any fixed strip |Im z|<pi/2 the factor (1+e^z |v_H|²) has no zero for real p, and its analytic log branch matches the real one; the original smaller complex momentum contour follows from the analyticity/compact separation of the actual norm-polynomial Gram expression continued from real data. No conjugation of z is interpreted as a holomorphic operation.

These formulas provide the first fixed-special occupied scalar and spectral supplier for the previous exact period trace log and stationary derivative kernels, at the literal flat stage. Curved actual stationary derivatives and full selected all-role integration still need their original separate bounds, not positivity of arbitrary physical overlap measure.
