# A positive-measure obstruction in the original Wilson law

This is an independent analytic stress test of a proposed *pointwise* clover majorant, extending the exact field witness in #239 beyond a measure-zero configuration. It is not a counterexample to the integrated numerator sign, and supplies no lower bound on its Haar integral. The full original model is retained.

## Statement

For every even admitted N (6 divides N, N>=36), at the original positive endpoint `m=1/2592`, `beta=4 log N`, let `L_x(U)` be the Euclidean norm of **all degree-one Grassmann coefficients in the four-spinor B_0(x)**. Let

`Ftot(U)^2 = sum_{y,rho<sigma} ||F_{rho sigma}(y)||_HS^2`,

where F is the original four-leaf matrix clover. For every q>0,

`ess sup_U L_x(U)/Ftot(U)^q = infinity`.                    (1)

This holds for product Haar measure and for the actual normalized positive-mass Wilson–Majorana gauge measure. It continues to hold after restricting to `S_W/g^2 < epsilon` and `max_p ||U_p-I|| < epsilon` for every epsilon>0. Restriction here only states where the counterexample neighborhoods lie; the physical integral used elsewhere is not replaced by that restriction.

Thus even an N-dependent finite constant cannot bound the complete linear defect by a positive power of the total clover norm almost everywhere at this endpoint. In particular a full Grassmann coefficient norm majorized by two clover factors is impossible. The conclusion concerns a coefficientwise pointwise proof strategy, not a source-contracted or integrated inequality.

## 1. Original links and the nonzero coefficient

Use the original generators `T_j=-i sigma_j/2` and links

`U_(y,1)=exp[(-1)^y0 u T_3]`, `U_(y,mu)=I` for mu!=1,

with any `0<u<1`. Even N gives the exact periodic wrap. The four original 01 clover leaves are `exp(-2s u T3), exp(2s u T3), exp(2s u T3), exp(-2s u T3)`, s=(-1)^y0. The other five clovers vanish. Hence Ftot=0 on this field U*.

Differentiating **all six** action plaquettes touching each link gives `X_(y,1),3 S_W=4s sin u` and zero for other direction/color combinations. Both endpoints of the original force give `E_1^3=-4s sin u`. The full Ward defect at U* is

`B_0(x)=4(-1)^x0 sin(u) gamma_1 lambda_x^3 + (g^2/4) [complete original cubic polynomial]`.

The cubic polynomial includes both hopping orientations, endpoint transports, all colors/directions and seam signs. It cannot cancel a degree-one coefficient. Since the original gamma_1 is unitary with Hilbert–Schmidt norm 2,

`L_x(U*)=8 sin u>0`.                                      (2)

This argument uses the full degree-one coefficient vector, not a projection that deletes the cubic defect. Any coefficient norm of the whole polynomial which controls its degree-one component inherits the obstruction.

## 2. Positive open neighborhoods, not just the displayed field

At fixed N every coefficient and every clover is an analytic function of the finitely many compact links. Consequently L_x and Ftot are continuous. For any finite C>0, the set

`L_x(U)>4 sin u`, `Ftot(U)^q < 4 sin u/C`

is a nonempty open neighborhood of U*. Every nonempty open set in the finite product of SU(2) groups has strictly positive Haar measure. On it, `L_x > C Ftot^q`. The zero set of Ftot has Haar measure zero: Ftot^2 is nonzero real analytic on the connected configuration manifold (a generic single-link perturbation has a nonzero clover). Thus (1) holds with the ordinary ratio defined almost everywhere, not just an assignment at denominator zero.

For an explicit useful denominator estimate, if every link differs from U* by at most h in operator norm, telescoping a product of four unitary links costs at most 4h. Including inverse leaves and the factor 1/8 gives `||F(U)-F(U*)||_op<=4h` per clover. With six planes and N^4 sites,

`Ftot(U)^2 <= 192 N^4 h^2`.                               (3)

Continuity supplies h_L>0 with L_x>4 sin u; any

`0<h<min(h_L, [(4 sin u/C)^(1/q)]/(sqrt(192)N^2))`

therefore lies in a violating neighborhood. No uniform lower probability is claimed for this neighborhood.

## 3. The actual positive-endpoint physical measure

At m+=1/2592, the original Wilson matrix is `D_W=m+W+K` with W nonnegative and K anti-Hermitian, also across the antiperiodic temporal seam. Thus `Re <v,D_W v> >= m ||v||^2`, so D_W is invertible for every gauge configuration. The original real Majorana Pfaffian is continuous and cannot change sign on the connected link manifold; in its stated vacuum orientation it is positive. The actual density `Z^-1 exp(-S_W/g^2) Pf(CD_W)` is therefore continuous and strictly positive everywhere. Every Haar-positive open neighborhood above has positive **physical** measure. No absolute-Pfaffian replacement is used here, and no positivity is asserted at negative mass.

## 4. Arbitrarily small original action and curvature

At U*, exactly N^4 action plaquettes are nontrivial, each with trace `2 cos u`. Hence

`S_W/g^2=beta N^4(1-cos u)<=beta N^4 u^2/2`,
`max_p ||U_p-I||=2 sin(u/2)<=u`.

For each fixed admitted N and epsilon>0 choose a nonzero u small enough that both inequalities are strictly below epsilon. They remain below epsilon on a sufficiently small open neighborhood, which can be intersected with the violating neighborhood in section 2. This proves the asserted restricted essential supremum. The particular scale `u=g_N^2/N^4` in #239 has cost at most `2/(N^4 log N)` and is one member of this same family.

The original source checker is replayed byte-for-byte at N=36 using its rational link specialization. Its complete cubic polynomial and action derivatives are retained. The neighborhood and positivity arguments above are analytic; the finite replay does not evaluate a Haar integral or certify an integrated sign.

## What this does not settle

The original numerator contains B_0 contracted with separated currents and then two full histories. At U* those currents vanish, and a neighborhood's contribution may cancel with others after integration. Equation (1) therefore does **not** refute an integrated relative bound, a Ward cancellation, or the existence of a tuned mass. The remaining missing signed projection in `signed_projection.md` must be estimated in the original integrated law. This is an original-model counterexample to one tempting replacement estimate, not a purported counterexample to B08.
