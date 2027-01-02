# Explicit third physical minimizing-frame jet and normalized hard-soft predictor for first CHILD matching

This supplies the missing third soft predictor germ used by ActualFirstUncutStationaryChildQuartic432, on the same original complete deterministic -1 geometry as the first uncut stationary Wilson problem. Exact physical log and sine Q3, including the cubic normalization correction absent at Q2. No arbitrary compact root, fitted kernel, native opaque K3 equality or score claimed.

Sources: primary November commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02 §7.1 full pair objective, §8.7 and Lemma9.2 actual minimizing branch; our accepted absolute mean-zero/rooted Q1/Q2 packet 6d16dad, literal -1 rectangle d451c80b, strict -1 evaluator de5f992e. Current repository 45ce40323324dbb3897467e97e394b13cbe824d3: ActualFirstUncutStationaryFromProtectedTable432.lean and n1/research/dot_actual_first_special_child_classical_scalar_sources_20261231/ActualFirstUncutStationaryChildQuartic432.lean (actualFirstHardMid3, actualFirstHardSoftNoise3, actualFirstUncutE3/S4 and full stationary exchange); same folder T12-actual-first-compound-stationary-child-C3-C4-fixed-initial-radius-dec31.md identifies missing actual QGerm3.

## 1. Exact ordered third BCH path jet

Use iPauli Lie coordinates, bracket [X,Y]=XY−YX, norm |X|²=−Tr X²/2; in native ordered iPauli axes bracket is −2 cross product. A 3-jet J=(J1,J2,J3) records the log coefficient of exp(t J1+t² J2+t³ J3+O(t⁴)). Define the exact ordered composition B(X,Y):

    B1=X1+Y1,
    B2=X2+Y2+[X1,Y1]/2,
    B3=X3+Y3+([X1,Y2]+[X2,Y1])/2
         +([X1,[X1,Y1]]+[Y1,[Y1,X1]])/12.

Multiply the truncated exponential series and apply log(1+Z)=Z−Z²/2+Z³/3 through degree3 to obtain this; every noncommuting order is fixed. Inverse is −J and B is associative through degree3. A physical negative step uses the negative of ALL three log coefficients at its true stored predecessor; a full reversed path uses reversed order and inverse, so its total log jet is the opposite of the full original path jet. Accumulate B over each literal actual lifted path with every visit separate. At the actual complete patch every reversed coordinate order occurs with its original equal weight. General input link jets A_e,B_e,C_e are allowed; intrinsic soft cubic uses B=C=0, actual hard-soft composition below supplies nonzero physical values.

## 2. Exact third stationary frame response

Use same original complete uniform ordered pair patch I of p0 sites, physical -1 radius (J+3)L−1, and normalized 24 actual orders w_o. Let P_xy,o have log jet (p_xy,o,q_xy,o,c_xy,o). Use physical TOTAL frame h_x, not merely native correction z after preliminary path gauge. As at Q2, use equivalent absolute mean-zero log gauge by common left multiplication of all h; local IFT in common left factor sets sum log h_x=0. Write log h_x=t u_x+t² v_x+t³ w_x, all three site means zero. Root-normalized h_r^-1 h_x is unchanged by common left factor.

Actual minimizing frame satisfies exact site stationarity

    sum_{y,o} w_o sine(h_x P_xy,o h_y^-1)=0,

where sine(g) is the real iPauli vector; incoming and outgoing variations coincide by true reversed ordered path and self pair is constant, exactly as prior Q2 proof. Let R=B(B((u_x,v_x,w_x),(p,q,c)),(-u_y,-v_y,-w_y)). R1,R2 are those from Q2. Its third coefficient is

    R3=w_x−w_y+R3^0,
    R3^0=B3(B((u_x,v_x,0),(p,q,c)),(-u_y,-v_y,0)).

All mixed commutators involving v and q and both BCH cubics are explicitly retained. Since sine(exp Z)=Z−|Z|² Z/6+O(|Z|⁵), the t³ stationarity equation is

    0=sum_{y,o} w_o [w_x−w_y+R3^0−|R1|² R1/6].

The full mean-zero normalization gives an explicit coefficient:

    w_x=− (1/p0) sum_{y,o} w_o [R3^0_xy,o − |R1_xy,o|² R1_xy,o/6].

No iterative third solve or opaque K3. This has zero total mean: setting unknown w=0 on both endpoints, the reversed pair product is exactly the inverse of forward, so R1,R3^0 change sign; the sine cubic changes sign also. The original matched reversal and equal normalized weights cancel the sum. The known u,v are the already exact Q1/Q2 responses; the unique actual small minimizing branch has these same coefficients by stationary equation and invertible completed mean-zero Hessian. Not differentiation of fallback.

The physical rooted frame's full third log jet is B((-u_r,-v_r,-w_r),(u_x,v_x,w_x)), not w_x−w_r alone. It retains all terms involving u_r,v_x and v_r,u_x and both root BCH cubics. At each actual ordered J-fold member d, use actual two endpoint rooted jets H_L,H_R and actual straight L-link connector P_d; put ℓ_d=B(B(H_L,P_d),−H_R). All repeated offset samples remain distinct.

## 3. True quaternion average, cubic normalization correction

For one sample exp(tℓ1+t²ℓ2+t³ℓ3), through cubic:

    scalar=1−t²|ℓ1|²/2−t³ ℓ1·ℓ2,
    vector=tℓ1+t²ℓ2+t³(ℓ3−|ℓ1|² ℓ1/6).

Average with the actual ordered J-fold weights summing to one. Let μ_j=E_d ℓ_j, A=E_d |ℓ1|², B=E_d ℓ1·ℓ2 and C=E_d(|ℓ1|² ℓ1). Average M has

    |M|²=1+t²(|μ1|²−A)+2t³(μ1·μ2−B)+O(t⁴).

Positive square root nonzero near zero. Dividing vector gives exact SINE coefficients Qsin1=μ1, Qsin2=μ2,

    Qsin3=μ3−C/6+(A−|μ1|²) μ1/2.

Recover log of normalized group: add |μ1|² μ1/6 to sine cubic. Thus

    Qlog1=μ1, Qlog2=μ2,
    Qlog3=μ3−C/6+A μ1/2−|μ1|² μ1/3.

B cancels from cubic vector because leading vector is order t. If all samples identical C=A μ1 and A=|μ1|², so Qlog3=μ3 as required. Generally the third log coefficient differs from average path third jets, unlike Q2. The actual actualOrdinaryPredictorLieRead is the SINE coordinate; coefficient of that read uses Qsin3. For BCH with soft-noise relative group use Qlog3 then take sine of entire relative product.

## 4. Actual raw hard-two + soft Q3 and outgoing child residual

At original raw hard positive two-child path with pure first potentials A_1,A_2, literal MID jets:

    V1=A_1+A_2,
    V2=[A_1,A_2]/2,
    V3=([A_1,[A_1,A_2]]+[A_2,[A_2,A_1]])/12.

Sign and predecessor literal; negative path is reversed two-child inverse, all three full MID log jets negate. Apply actual signed physical MID center map to these jets before evaluating complete soft predictor. Feeding (V1,V2,V3) to above algorithm automatically includes Q1(V3)+D Q2(V1)[V2]+Q3(V1) with all mixed orders. Exact hard log germ t(V1+tV2+t²V3) of current child source, without division by t or accepting opaque third derivative.

For physical coarse potential B_h on same signed channel, soft relative group exp(t B_h) Q(t)^-1 has log jet B((B_h,0,0),−Qlog):

    J1=B_h−Q1,
    J2=−Q2−[B_h,Q1]/2,
    J3=−Qlog3−[B_h,Q2]/2
           −([B_h,[B_h,Q1]]+[Q1,[B_h,Q1]])/12.

Sine third coefficient J3−|J1|² J1/6. This directly supplies actualFirstHardSoftNoise3 / E3. With one original sqrt(κ/384) on sine rows and true color fourth correction κ/(8*384)|J1|⁴ per signed bond, soft quartic is κ/384 (J1·J3+|J2|²/2−|J1|⁴/24), exactly E1 E3+E2²/2 plus chord correction. Fine Wilson counted once with same log-to-sine conversion on its true raw plaquette. No hard noise or determinant.

Use previous actual full tree stationary a_lin and force f. Outgoing C3 residual is true finite P3(a_lin,B) minus actual outgoing hard-two+one-soft represented base cubic. Outgoing fourth residual is actual P4(a_lin,B)−f^T H0^-1 f/2 minus outgoing base quartic and entire fresh outgoing C3 transported quartic. This matches existing actual child elimination identity: above Q3 closes its missing local predictor germ. Raw top Wilson C3/C4 matching through degree4 remains upstream signed identity, not new numerical zero.

At fixed first stage these jets are explicit homogeneous polynomials of finitely many physical link coefficients with exact rational bracket and normalized sums (plus already fitted full tree solve). Actual full stationary weighted inverse gives finite rooted price; each ordered path/frame occurrence costs fixed support polynomial, no period factor. Polarizing complete stationary residual against outgoing base gives genuine finite mesh tensors; existing coupled Laurent/Hodge based-curvature source must still supply universal-cover limit, Ward-compatible absolute division, exact child tensor decoder and original output masks. New Q3 eliminates named local obstacle, not those global generation steps. Current source evaluator must be rebound to precise original measured/complete fixed geometry, not +1 patch or unrelated nonflat z. No score.

verify.py independently checks exact rational noncommuting third BCH using truncated quaternion exp/log, complete matched-pair third stationarity with nonzero sine correction, normalized mean log/sine conversion and physical soft-noise quartic chord identity. Finite test diagnoses algebra; full analytic branch and exact physical signs follow derivation above.
