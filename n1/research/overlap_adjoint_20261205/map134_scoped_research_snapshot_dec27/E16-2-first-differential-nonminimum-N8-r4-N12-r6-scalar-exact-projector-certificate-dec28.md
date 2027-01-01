# Exact first-differential scalar upper ranks at two nonminimum indices

Research-only finite computation plus conditional physical consequence. Original #1103 first differential as in First (2), no change to its calculations. Script check_E16_first_nonminimum_scalar_N8N12_exact_projector_dec28.js; all arithmetic exact over F_1000003, and integer character counts via BigInt. Root independently replayed cloud Node exit0, empty stderr, exact matching receipts. No grade.

## 1. Conventions and proof of certification

Use divided Taylor coefficient c_{d-b,b;u}, odd positive order d, spin coordinates b=0..d and color u=0,1,2 corresponding to the basis of First §5 with [f_i,f_j]=(j−i) f_{i+j−1}. Order letters by (d,b,u). Color Cartan weight 2u−2 and derivative Cartan weight d−2b. Raising/lowering on the color coordinate are E_c u→u+1 coefficient −(u+1), F_c u→u−1 coefficient −(3−u), out-of-range zero. On divided derivative coordinates E_s b→b−1 coeff d−b+1, F_s b→b+1 coeff b; check raising/lowering [E,F] equals their actual Cartan weights. These are the divided versions of First §5 and #1103 Character lowering. Extend by even Leibniz to exterior monomials with correct sorting sign. δ split of c_{A,u} into positive U,V and color i,k with i+k=u+1 uses coefficient k−i and no multinomial (divided Taylor convolution); take only increasing pair of resulting odd letter IDs, because half in δ[c,c]/2 cancels the two orders. Insert pair at original slot with odd Leibniz sign (−1)^position, sort with exterior sign, repeated odd letter zero. This is exactly First (2) in the divided basis.

For fixed odd length r and total degree j, joint invariant dimension is the integer Cartan character subtraction m00−m20−m02+m22. Compute by multiplying one factor (1+t v^d z^{2u_col−2} w^{d−2b}) per letter, truncating length and degree. The code uses dynamic maps and BigInt. Decompose by multiset of individual derivative orders; characters independently multiply for each wedge power of the degree block. Degree cap j−r+1 is safe for all words of positive slots. In each candidate block compute its exact character multiplicity; skip zero blocks and generate joint weight-zero monomials until invariant basis rank reaches the true block dimension.

On joint weight zero form the integer polynomial projection
P = [∏_{l=1}^{r}(l(l+1)−F_c E_c)] [∏_{l=1}^{j/2}(l(l+1)−F_s E_s)].
Weights in both factors for the specified j even are even doubled weights, so every relevant spin is integer. On Cartan-zero component of spin l, FE eigenvalue l(l+1); color spin ≤r, derivative spin ≤j/2. Hence P in characteristic zero is a nonzero scalar multiple of the projection onto simultaneous SU2×SL2 invariants. All positive factors on spin zero are nonzero modulo p=1000003; script explicitly verifies prime by trial division q=2,...,1000 (q²≤p). A modular independent set of P-projected columns consisting of exactly the integer character dimension certifies that the corresponding exact rational invariant space is spanned. The modular row operations only produce combinations of these exact invariant vectors; pivots invertible mod p. This is the standard exact rank-lower certificate, not a probabilistic inference.

Apply the exact δ formula to the invariant basis at target and at preceding odd count. Check both raising maps annihilate each output, and δ² on every basis input. Modular elimination gives lower bounds on actual outgoing and incoming ranks. Since δ²=0 in the exact Lie algebra, rank-nullity gives scalar cohom upper dim_target−rank_in−rank_out. All modular multiplications (including elimination) are below p² times fixed small factors, hence <2^53, exact JS integers; dimensions count BigInt. No massive/physical matrix in this certificate.

Actual script outputs:

["basis",3,8,3,175,3,3,3]
["basis",4,8,8,325,8,23,4]
["r,j,dim,in,out,upper",4,8,8,3,4,1,"words",1703]
["basis",5,12,51,5700,51,577,11]
["basis",6,12,47,4856,47,592,7]
["r,j,dim,in,out,upper",6,12,47,26,21,0,"words",33214]

Basis columns format: r,j,exact scalar dim, joint Cartan-zero dim, certified basis count, projected monomials examined, nonzero scalar degree blocks. Root independently replayed cloud Node with same six outputs, exit0 and zero stderr. Neighbor r7,j12 exact scalar dim29 (Cartan zero1863); not needed for upper.

## 2. N=8,r=4 above minimum

Here c(4)=6, h=0 j8 excess two. h=1 would have j6 at minimum, but r+h odd implies zero by new Minimum; h≥2 below minimum. Thus only h0 scalar possible in full first group at N8,r4. The certificate gives h0 scalar H≤1. It is exactly 1: the divided jets S_{20},S_{11},S_{02} form derivative spin one, and 4 S_{20} S_{02}−S_{11}^2 is invariant (E_s S02=S11, E_s S11=2S20). Each S jet is δ-closed. On common color axis choose exterior word of x_{01}, x_{10}, x_{03}, x_{30} in the fixed order. S20 has pair (01,30) determinant magnitude3, S02 has (10,03) magnitude3; this exterior coefficient of 4 S20 S02 is ±36. S11² cannot contain these four letters since no pair sums to (2,2). Every δ-boundary restricts zero, so this is a nonzero scalar cohom class. Hence scalar ker R0 is zero, generated by positive derivative S products. Physical zero follows from exact previously reviewed separated-product incoming lemma; both factors are exact derivatives of physical Φ. Nonzero opposite-spin associated-grade H vanishes by Ring double lift. Thus under First/Ring/Expansion/Curl original physical assumptions H(grβ)=0 at N8,r4, n2,w10,β12,c_ph0. No claim scalar axis entire exterior dimension (which is 2 here); the image R0 on actual δ H scalar is one line.

## 3. N=12,r=6 above minimum

Here c(6)=11, h0 j12 excess one. h>0 implies j≤10 below minimum, so first scalar target solely h0. Certificate scalar dim47 and incoming≥26 outgoing≥21 exhaust 47; scalar δ H=0, hence ker R0 scalar zero. Nonzero opposite spin physical associated-grade H vanishes by Ring double lift. Under same original assumptions actual H(grβ)=0 at N12,r6,n3,w15,β18,charge2. This proof uses no new physical higher map; first scalar zero plus exact filtered spin elimination suffice.

Neither result asserts a general above-minimum R0 injection in all spins or all h, and neither modifies #1103 finite algebraic theorems or E08/E16 grading. Independent exact source-convention audit requested before public proof-only integration.