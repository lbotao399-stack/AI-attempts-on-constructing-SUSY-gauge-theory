# QR literal trace exact modular polynomial identity transcript

Signed /root/944_ward_math Dec27. Full script check_E15_QR_literal_trace_exact_rational_polynomial_multimod_full_dec27.py. Initial rank349 fit at 67108837, also 20 independent extra points checked. Candidate exact rational coefficients denominator 24, numerator max 9367776, saved E15-2-QR-literal-trace-IBP-exact-scalar-polynomial-candidate-dec27.json. Eight subsequent independent distinct 26-bit primes each full unisolvent rank349 PASS. All primes exact trial verified, sqrt root i²=−1 and Ω²=13−6e1+2e2 exact; no divisor zero, rank unit pivots.

progress 67108837 128
progress 67108837 256
FIT 67108837 3.350097417831421 coeffMax24 9367776
PRIME rank 67108757 349
progress 67108757 0
progress 67108757 128
progress 67108757 256
PASS 67108757 349 2.5547497272491455
PRIME rank 67108709 349
progress 67108709 0
progress 67108709 128
progress 67108709 256
PASS 67108709 349 2.5900321006774902
PRIME rank 67108693 349
progress 67108693 0
progress 67108693 128
progress 67108693 256
PASS 67108693 349 2.5598433017730713
PRIME rank 67108669 349
progress 67108669 0
progress 67108669 128

progress 67108669 256
PASS 67108669 349 2.5998568534851074
PRIME rank 67108661 349
progress 67108661 0
progress 67108661 128
progress 67108661 256
PASS 67108661 349 2.8475852012634277
PRIME rank 67108597 349
progress 67108597 0
progress 67108597 128
progress 67108597 256
PASS 67108597 349 2.973151922225952
PRIME rank 67108493 349
progress 67108493 0
progress 67108493 128
progress 67108493 256
PASS 67108493 349 2.9041786193847656
PRIME rank 67108453 349
progress 67108453 0
progress 67108453 128
progress 67108453 256
PASS 67108453 349 2.7358977794647217


All 9 primes product=27606200902409237190942441460687040964249090645308271589738853556745861, bit length 234. Final command EXIT0.

## Deterministic polynomial identity (not statistical modular sampling)

Use Laurent variables z_j=exp(ip_j/2). Assign weight1 to c_j=cos p_j,s_j=sin p_j,w,ω,d, and .5 to midpoint factors. Denominator H ω^5(1+ω)^3d³ (H=2(4−e1), d=ω+w) clears the complete exact analytic G+C_IBP and reduced spin B. D1 hard-soft uses at most one hard projector 1/ω and divided difference 1/(ω+1), with one derivative preserving degree and adding at most ω² or 1/(ω+1); D2 B term has at most two hard projectors and one soft, minority divided differences products 2ω(1+ω) or (1+ω)^2, one soft derivative costs at most further ω² and one energy sum; safe ω^5(1+ω)^3. B trace Kc denominator d; first inverse derivative explicit K_B divided ω d², q derivative adds ω² or d once, combine hard-soft E0 gives safe ω^5(1+ω)^3d³. C_IBP e_d denominator ω³ times axial R_K with ω²d³ (denominator derivative vector term has zero axial trace), second RE denominator ω³ and ∂X ωd². Gauge R_E denominator ω³, U denominator (1+ω)d, plus H. Net degree in weighted variables is ≤1 (indeed ≤0 for the reduced expressions); denominator degree12, numerator degree≤13. Full source periodicity: each hard tangent midpoint factor changes sign under a 2π shift in its own component, always paired with velocity complex exponential or cosine or hard curvature same midpoint factor. The other components have ordinary integer phases. Thus every Laurent exponent even. The full chirality parity-normalized plane trace average is invariant under signed permutations, using Pin transformation Γ→det(O)Γ and chirality exchange for improper O, original R axial sign compensated by the −χ normalization. Therefore after replacing sin²=1−cos² and reducing ω²=13−6e1+2e2 the numerator is symmetric in cos with weighted degree≤13 and degree≤1 in ω. Basis size349. (This averages the SAME physical χ− BZ integral, not an unrelated full unweighted Weyl trace.)

Real Laurent: treat gamma algebra abstractly over reals, Γ real Clifford product. cos and i sin are real Laurent, so W, midpoint H1 stripped Γ(cγ−i b), D0,D1,D2 and Kc are real Laurent Clifford expressions. A single q derivative introduces i from phases, divided by i in radial reader, hence B is real Laurent. C_IBP e_d=−i∂d is real, R_K and R_E real after radial, X=γsin/d is pure imaginary Laurent and ∂_d X real. Gauge F_hard=−i times sine and U=i(X cosine+sin half) real. Clifford traces in form F† simply reverse/sign real words. Thus no complex coefficient height ambiguity despite modular sqrt(-1).

Conservative coefficient height: before symmetric conversion work directly in Laurent coefficient ℓ1. cos/sin/half-trig have ℓ1≤1, w≤7,d≤8,1+ω≤2,H≤16. Hard projector numerator ≤6, one derivative cleared by ω³ ≤45 using ω' numerator≤8. D2 derivative clear specified common denominator ≤2^40 (very loose: ≤6 sign cases, three projectors and two vertex factors, values from prior independently audited qS bound including harder two-gauge paths). Kder from X numerator≤4/d and X' cleared ωd² numerator≤44 gives safe ≤2^14; D1 derivative ≤2^16. Product with other factors, missing common denominator factors H(d)^3(1+ω)^3 at most 2^16, spin traces/covariance/color sums and term counts <2^16. Even bounding largest D2′ product by 2^56 then these two factors gives Laurent ℓ1<2^100 for complete numerator. ω² reduction replaces pairs by polynomial Laurent ℓ1≤49; at most six, factor<2^36. All fixed rational denominators divide D0=2^64·3^16 (dyadic midpoint trig and projectors/divided differences, 1/2 radial and 1/4 trace and 1/12 Weyl/plane average, no other constants); conservative bit length<90. Hence each real Laurent coefficient after clearing denominator <2^226. Candidate coefficient ℓ1 before Laurent substitution <2^31 and degree13 gives far smaller bound; cleared difference <2^227. These bounds are deliberately overlarge. Degree13 rank proof gives every reduced symmetric coefficient congruence mod all primes; substitute back elementary symmetric cos Laurent polynomials (constant rational denominators are units) to conclude each cleared REAL Laurent coefficient difference divisible by exact 9-prime product >2^233. It must be zero by height. This certifies exact analytic polynomial identity once independent reviewer accepts the denominator/degree/height and source reduction, not probability.

Exact stable algebra: cos elementary e=(4−E1,6−3E1+E2,4−3E1+2E2−E3,1−E1+E2−E3+E4) with nonnegative d_j=1−cos p_j and E_j=e_j(d). Set ω²=1+2E2, δ=2E2/(ω+1), d=E1+δ. Transform numerator N0+ωN1 into P+δQ. Exact polynomial division in the ring modulo ω²−1−2E2 cancels ω², (1+ω) and d once, leaving stable denominator 2E1 ω³(1+ω)²d², P31/Q17 rational monomials in E. Reduced stable JSON saved. Origin P=−6E1²+O(E1³), Q starts weight2, consistent exact IR code −3/(2r²). The interval integrates sign FLIPPED (literal T′ coefficient). No physical normalization claim in this modular certificate alone.
