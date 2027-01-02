# Strict finite fixed-pair heat normalization at every real onsite mass

**New finite mathematical result.** On the actual literal doubled fine Haar gauge law, even fermionic side N, all-AP fermions, fixed constant real pairing and T>0, the full finite heat partition with real onsite mass m is strictly positive for every real m. This strengthens the earlier tiny strict half mass interval. It does not assume a physical mass gap, index divisibility, a lower bound on the sign-overlap inverse, or replace the gauge law. No uniform-in-N lower bound, interacting fit, or reference gate is claimed here. Proof at source/mathematical level; strict Lean replay pending.

## 1. Exact native crossing feature and its entire integrated half

Source pin: reference port #1639 886cfeabfa1d5407e5c06ebb1895c4e19ae4b608, upstream native commit 986dd35e0c0c930b90b0cd5886fb066ff7126be0. Paths below relative to YM/CF. Use the exact geometric fixed-C/raw reflection and ordered source identification already in ACTUAL_FIXED_PAIR_RAW_HEAT_RP and ACTUAL_FREE_REAL_MASS_HEAT_REPAIR on this branch. The actual fine reflection time plane passes through fine sites, no physical gluino lies on it. The moved time AP cut is at the far crossing, then literal opposite cut recovered by diagonal site signs. Fixed shared tangential fine links x. Reflect/Paste.tiedK and the physical fine plaquette split give the literal weight exactly w0(x) w_x(y) w_x(z) on independent positive-half Haar y,z. Each factor is real nonnegative, continuous and strictly positive on some neighborhood of the corresponding identity configuration (the fixed literal c is 1 near identity). Boundary plaquettes counted once. The entire original scalar heat multiplier is retained by the actual quant(grow H T) identity, not erased. The centered mass contributes the positive common exp(6mN^4).

Let S be colony, H_S(y)=Ledge*wiel(y)*Ledge restricted to one-particle positive-half sites. Write g(y)=dg(H_S(y)); trace zero by Reflect/Hamilton.trayH, and second quantization is the actual number-conserving dg. Denote by theta the actual anti-linear multiplicative Fock half reflection (odd parity phase included). Reflect/Carrier.waking, Hpair and Reflect/Pad.accomplish prove the exact decomposition of the glued generator into

    G = opposite g + direct g,
    A = sum over physical crossing columns a and both signs of tile(true, o_a),

where o_a(y)=create(b_a(y)) or remove(b_a(y)), b_a(y)=enter(U_y)e_j or exitK(U_y)e_j. This is not a spanning assumption: Pad's hb formula literally lists those two factors with the actual chord(true) and native index j. Reflect/Beam.lower and upper are the real cross-half hop factors, lower=(lowB_i tensor matter(U(node−i,i)^−1)) on Begin and zero elsewhere, upper=(highB_i tensor matter(U(node,i))) on Finis and zero elsewhere. Reflect/Beam.entryH/exitH give the actual minus and pin in the cross-block products. No independent field or crossing amplitude. For t≥0, exp(tG)=tile(false, exp(tg)), since the opposite and direct even matrices commute on disjoint mode sets. Reflect/Cone.multiplied gives the exact product of these parity tiles, including every fermionic sign.

The seed of the literal fixed-C heat law is the actual Reference.harvest exp(seedR(upperP,C)) acting on linearB. Its half split is exact by Reflect/Initial.two_fields, seed_add, theta_seed and the invariant constant pairing. Let s be its positive-half exponential. Let M_m be the actual half raw mass polynomial defined by the insertion exp[-m/2 Σ λ^T C_t λ] under the multiplicative ordered letter map. Both are genuine parity-even half operators, not merely in the closed cone. Hence their full product is the even tile on each side of heat. Include w_x(y) as a real half scalar. In the operator norm the Dyson series is absolutely convergent uniformly on the compact finite half gauge coordinates:

    exp(T(G+A)) = sum_{n≥0} ∫_{0<t1<...<tn<T}
       exp((T−tn)G) A exp((tn−t_{n−1})G) ... A exp(t1G) dt.

Each length-n norm is bounded by exp(T||G||)(T||A||)^n/n!, uniformly. Expanding the finite sum A in each term and applying Cone.multiplied, the exact full scalar half pairing is consequently a sum of nonnegative integrals, not merely the inequality from Cloud closure. By Reflect/Paint.factor_pos and theta_square each time feature for an ordered column/sign list is

    | ∫ dy w_x(y) ⟨v_+| M_m exp((T−tn)g(y)) o_an(y)
          exp((tn−t_{n−1})g(y)) ... o_a1(y) exp(t1 g(y)) s |v_+⟩ |².

Here v_+ is the actual upper occupied basis restricted to the positive half; the original reference v is upperP and slide_plus/movedCol are the exact theta basis hypotheses. Even half product acts as identity on the other half, so the full diagonal factor is the displayed half diagonal; any fixed ordering phase of the half basis cancels in that diagonal. Use the very same integrated half Haar weight, not pointwise amplitude. All these squares have positive coefficients (the crossing coefficient in Pad is 1 in the normalized tile notation).

For any shared x with w0(x)>0, if the conditional partition were zero then for every n and every actual crossing list the integral over the nonempty open time simplex of that square would be zero. The entire integrated half amplitude is continuous (indeed real analytic, extends entire after complexifying the time variables): H_S and all b_a are bounded continuous on the compact finite half gauge space, m fixed, so each time derivative of the finite-dimensional exponential can be integrated, with uniform bounds on compact complex time domains. Thus each amplitude vanishes on the whole open simplex and by analytic continuation on all real times, with every partial derivative at t1=...=tn=0 equal to zero. This analytic statement is made after the full half integral. No positivity inference at a fixed interior gauge configuration is being used.

## 2. Extract an actual full vacuum projector from those derivatives

For an arbitrary chosen list, move the heat factors to the left algebraically:

    exp(Tg) [exp(−tn g)o_an exp(tn g)] ... [exp(−t1 g)o_a1 exp(t1 g)].

Every independent mixed derivative at t=0 gives the same ordered product with the factor o_a replaced by (-ad g)^k o_a. CAR/second quantization gives
    (-ad dg H_S)^k create(b) = (−1)^k create(H_S^k b),
    (-ad dg H_S)^k remove(b) = remove(H_S^k b).
This convention uses creation linear, removal conjugate-linear, H_S self-adjoint. For real derivatives the factors (−1)^k are harmless fixed real signs. If a column vector is a fixed complex linear combination of enter columns, use the corresponding linear (creation) or conjugate-linear (removal) combination of the zero identities; the same vector occurs on the two sides of the CAR projector. The integral of every such full ordered derivative remains zero under the zero-partition hypothesis.

Let M=N/2 be the number of positive-half time layers. Choose all fixed basis spin/color/spatial vectors in the gamma_time=−1 eigenspace on the Begin layer, dimension B=6N^3. Use b_a(y)=enter(U_y) applied to those fixed input vectors. There are D=2MB=12MN^3 physical one-particle modes in the half. Consider the exact square Krylov matrix V(y) with columns H_S(y)^k b_a(y), k=0,...,2M−1, all a. Its determinant may vanish for some y; no inverse is taken.

At the actual flat gauge field, take the spatial AP Fourier transform (all spatial AP cuts preserved by the move of only the time cut). For each spatial momentum p_j=2π(k_j+1/2)/N, W_sp(p)=Σ_{j=1}^3(1−cos p_j)>0. Reflect/Hamilton.supportH gives H=3Γ+Σ directional Vplus+adjoint. On the open-time half, the spatial onsite block after this Fourier transform is Γ(W_sp+iΣγ_j sin p_j). The second term preserves the gamma_time=± blocks (both Γ and spatial gamma anticommute with gamma_time); Γ W_sp interchanges them invertibly. The forward time hopping −Γ lowB maps the next-layer minus eigenspace to the previous-layer plus, and its adjoint maps previous plus to next minus; there is no AP seam within the open half. Therefore in the ordered block chain
    (Begin,−),(Begin,+),(next,−),(next,+),...,(Finis,+),
the spatial momentum matrix is block tridiagonal. The off-diagonal maps along its chain are alternately W_sp Γ and −Γ restricted to the matching rank-two spin blocks (color identity), all invertible. Each H^k applied to the initial minus block has no support beyond chain block k and its block k is the product of the first k off-diagonal maps. The Krylov matrix is block triangular with invertible diagonal blocks. This proof includes M=1. All AP spatial momenta satisfy W_sp>0, so V(flat) is invertible in the entire half, also in position coordinates by Fourier unitary. The boundary enter columns at flat are exactly the initial minus basis, up to fixed unitary phases; both cross factors are genuine gauge rotations, continuous. The determinant of V(y) is consequently nonzero in a joint open neighborhood of all shared and half links equal to identity. We use no lower spectral bound for nonflat H_S, and no physical mass gap.

Name the D columns of V(y) as v_1(y),...,v_D(y). With n=2D choose the actual crossing list and derivative orders corresponding to
    remove(v_D)...remove(v_1) create(v_1)...create(v_D).
By exterior CAR this product is precisely
    |det V(y)|² |empty⟩⟨empty|
on the half Fock space: the product of creations is determinant times the top creation, and reversed conjugate annihilation is its adjoint. The complete vacuum projection holds even for singular V by polynomial identity. This is why the same gauge-dependent columns and correct reverse operator order matter. No sign persists except the known constant real derivative signs, and no inverse or gauge-dependent linear coefficient is required.

## 3. Nonvanishing actual mass and seed empty coefficients

Check the literal constant J-paired local basis. J real canonical two-by-two skew block, raw letters L1=a1+a2†, L2=a2−a1†. In the ordered (empty, filled=a1†a2† empty) pair sector,
    L1 L2 = [ [-1,-1], [1,1] ],
and its square is zero. The actual C_t=JΓ local chiral sign is + for the upper pair and − for lower. Hence the raw mass factor on each upper pair is I−m L1L2, on each lower pair I+m L1L2. Its left half reference row is (−m,1−m) on upper (reference filled), and (1−m,−m) on lower (reference empty). All distinct pair operators are even and commute. The bra M_m acting on the true empty Fock state thus gives a constant nonzero number (−m)^{u}(1−m)^{l} up to the fixed basis order phase, u and l the number of upper/lower pairs in the half, for m not equal to 0 or 1. This is the raw mass, not an arbitrary centered multiplication.

The actual seedR in Fock/Reap is half of upper star-J removal dyad plus lower J creation dyad. In each upper canonical pair exp(seedR) acting on filled has nonzero empty coefficient (+1 in the displayed order for J=[[0,1],[-1,0]]: −a1a2 on filled gives empty). In each lower pair its vacuum term is 1. Thus the exact fixed half seed s|v_+⟩ has a constant nonzero empty coefficient, again independent of the gauge field. The original reference unit phase is fixed and irrelevant for its nonvanishing. dg(H_S) is number conserving and annihilates empty, so exp(Tg)|empty⟩=|empty⟩.

Our chosen time derivative of the entire half feature therefore equals a fixed nonzero scalar c_m times
    ∫ dy w_x(y) |det V(y)|².
For every shared x in a sufficiently small neighborhood of identity this is strictly positive times c_m: continuity and nonzero determinant on an open half link neighborhood, full-support finite Haar, and original w_x>0 there. No phase cancellation: all remaining integrand is real nonnegative. This contradicts its required zero. Thus the conditional scalar partition is positive for these shared x, and the true shared weight w0 is strictly positive on an open such set. The full literal finite heat partition is strictly positive for every m≠0,1. The common centered exp(6mN^4) is strictly positive as well.

At m=0 or 1 one can also use the simpler exact finite heat argument. For every finite gauge field H is self-adjoint and ||Γ tanh(TH)||≤tanh(T||H||)<1. Thus D_T−mI=(I+Γ tanh TH−2mI)/2 never singular at either endpoint, as T continuously ranges from 0 to the given finite T. In the same actual fixed real J basis, H and Γ commute with antiunitary J K (the exact constant-pair/native adjoint source); the skew matrix A=C_t(D_T−mI) satisfies A J=J bar A, so bar A=J^T A J and Pf(A) is real (det J=1). At T=0 it is (1/2−m)^{6N^4} Pf(C_t); the physical oriented Pf sign is positive for m=0 and m=1 because 6N^4 is even. It cannot change along the nonsingular real Pf path. The exact complete heat multiplier and literal gauge weights are nonnegative, strictly positive near flat, yielding strict partition positivity at these endpoints too. This finite regulator argument asserts nothing about physical D_T inverse at mass-tuned m or the sign-overlap limit.

## 4. Scope and independent arithmetic

check_strict_heat_krylov.js independently checks exact finite-field ranks of the real-space actual all-AP W_sp (N=2,4,6), exact block-chain Krylov ranks for 16 test cases, all 1225 exact two-mode determinant vacuum-projector products, and literal raw two-slot CAR matrix/nilpotence. The valid mathematical proof is the exact block-triangular and analyticity argument above, not numerical rank extrapolation. Checker receipt: {"allAPSpatialRanks":[8,64,216],"exactKrylovCases":16,"exactVacuumProjectorCases":1225,"rawPairAndNilpotence":true}.

This eliminates the strict denominator root obstruction throughout the actual finite fitted real mass range on this fixed-C auxiliary law. It does not prove a quantitative lower bound uniform in the selected history, a nonzero physical sign-overlap denominator, the physical normalized limit comparison, or a common interacting mass/wave/gauge fit. The original finite-heat pressure, physical cutoff, ordered marks and actual positive test support must remain in those tasks. No Lean replay or score claim.
