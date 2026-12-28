# A weighted high-energy Ward remainder, with the thermal seam retained

Issue #16 / E07-wilson; Wilson–Majorana. Human operator: Guo Shaoyang.
Author: OpenAI Codex (ChatGPT). This is an additional bounded contribution;
human owner lbotao399-stack is unchanged. Independent acceptance review: pending.
Base and all mathematical source bytes: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
`shaoyang_weighted_sources.json` binds their SHA-256 hashes. No unmerged PR
is used as a lemma. Live #16 handoff and author PRs #166, #207, #223, #238,
#239 were inspected; their finite thermal transfer bounds do not replace
an estimate on the retained low source coefficient here.

## 1. Exact object and what is subtracted

CW = `stage30_20261124/wilson/ward/current_and_ward.md`, SLD = the sibling
`source_link_derivative.md`, HE = `stage35_20261124/currents/local_high_energy_subtraction.md`.
Paths are relative to `n1/research/`. The existing E07 README is the full
bare inventory, including its warnings about negative mass. We retain its
normalization: N^4 sites, 3 divides N, a=ell/N, g_N^2=K/log N,
|m|<=1/2592, full compact SU(2) links and the full adjoint Majorana field,
spatial periodicity and temporal antiperiodicity (AP).

Let J_mu(f,h) be HE (1), with the complete current row S_mu and curvature
spectator row, and let J_mu^H, T_mu^5, J_mu^L be respectively its high
part, degree-five sampled differential subtraction and exact residual
minor. Write

    J_mu = T_mu^5 + J_mu^L + R_mu^H.                    (1)

This is an exact split, not a declaration that the low part is small.
At physical kernels J^L is the original Pfaffian minor minus the high
Pfaffian coefficient, not a divided inverse. Fix a constant external
spinor component; estimates use the external matrix norm, so no trace
projection replaces the physical current. Sum components when needed.
For a dimensionless smooth thermal profile f, put

    d_mu,a f(z) = [f(z+a e_mu)-f(z-a e_mu)]/(2a),
    W_a(f,h) = -sum_mu J_mu(d_mu,a f,h).

The shifts use the thermal continuation. This is the physically normalized
CW (21), with its source transformation and its COMPLETE defect:

    W_a = C_a - D_a,
    O_phys(h) = a^(1/2) sum_y gamma(F_y)lambda_y h(ay),
    C_a = <Q_(a^(-1/2) f) O_phys(h)>,
    D_a = sum_(x,y) f(ax) h(ay) <B_cell(x) gamma(F_y)lambda_y>/g.
                                                               (2)

Here W_a uses the canonical current J/g; all external charge/spin
contractions and ordering are those of CW (21). Indeed CW's parameter
is a^(-1/2) f, the spectator supplies a^(1/2), and their product cancels.
The divergence side becomes -sum D^c f <S_cell O_cell>/g, exactly
-sum J(d_a f,h)/g. All J's in (1) are divided by g when used in (2).

Thus, defining T_W=-sum_mu T_mu^5(d_mu,a f,h)/g and
L_W=-sum_mu J_mu^L(d_mu,a f,h)/g, the useful renormalized identity is

    D_a + T_W = C_a - L_W - R_W.                       (3)

The left side is only this prescribed high subtraction of the defect
pairing. It is not the fully tuned renormalized supercurrent. In particular
(3) does not subtract or control electric/magnetic mass mixing.

## 2. One proved weighted estimate in the original scale law

For 0<=m<=1/2592, any additional smooth gauge observable G with finite
supremum norm, and smooth thermal h with
H6(h)=sum_p |h_hat(p)| |p|^6 finite (thermal momenta of HE §4), the
sampled subtraction satisfies

    ||R_W[G]|| <= (144 M6/6!) ell^7 N^(-17/8)
        sqrt(log N/K) ||G||_infty
        [sum_mu ||partial_mu f||_infty] H6(h).          (4)

This is uniform over the whole compact gauge domain and the displayed
nonnegative mass interval, at fixed ell,K and test seminorms. M6 is the
explicit finite Fourier-moment constant in HE (10); its value depends on
the fixed smooth cutoff. No numerical onset or claimed value of M6 is
hidden in (4). If the spectator also has canonical 1/g normalization,
replace sqrt(log N/K) by log N/K.

Proof: HE (12) for the actual current gives 144 M6/6! times
V a^7 b^(-7) ||d_mu,a f||_infty H6(h). The exact averaging formula

    d_mu,a f(z) = (1/2) integral_(-1)^1 partial_mu f(z+s a e_mu) ds

implies ||d_mu,a f||_infty<=||partial_mu f||_infty, including seam-crossing
intervals on the thermal cover. V=N^4 and b=N^(-1/8) give
V a^7 b^(-7)=ell^7 N^(-17/8). Sum mu, divide by g and use the
nonnegative Pfaffian averaging step of HE §7. This proves (4).
For G, apply the same fixed-field bound before averaging. The identity
(3) then has Q(G O)= (QG)O+G QO: QG must be retained even if ||G|| is small.

Dimensions (mass convention): [lambda]=3/2, [F]=2, [S]=7/2,
[B_phys]=9/2, [d_a]=1; J has length dimension +1 for dimensionless
profiles, while W and the two-volume B–spectator pairing have dimension
zero. In (4), ell^7 cancels the one derivative on f and six on h.
The factor a in HE (1), and the 1/a in d_a, cannot both be discarded.

For HE's ordinary coefficient-density subtraction, apply its (15d) to
(d_mu,a f)bar partial^j h. Its seminorms are uniformly bounded by those
of f through order 8 and h through order 12. The current's extra a
improves the worst density error to C(f,h,ell) N^(-31/8)/g.
The local link replacement of HE §6 adds C_P N^(-P)/g for every fixed P,
with its explicit Fourier tail prescription. Radius <=ell(N^(-1/2)+4/N).
These are separate errors; (4) itself uses the exact sampled subtraction.

## 3. Complete audit after this subtraction

| Object in CW/SLD | What survives in (3) and what remains missing |
|---|---|
| m chi^E + m chi^B | Physical m/a coefficients and all mixing remain in D_a; one tuned bare mass does not prove cancellation of both channels. |
| gamma(F) W lambda | Full Wilson term, classically a times dimension 11/2; needs the signed source-weighted remainder, not its classical coefficient. |
| Point-split cubic | Both hopping orientations, g^2/4 coefficient, endpoint transports and AP signs retained; coincident Fierz zero is not its cancellation. |
| -R_product, -R_Bianchi, -R_force | All retained with CW (19) signs; smooth-field order a^2 supplies no fluctuating-field bound. |
| Source contact QO | All fermion replacements with graded signs AND link derivatives of curvature/smearing/path rows; QG if present. Disjoint fermion supports alone do not remove gauge-row contacts. |
| SLD (7) | (Xw)(K M0+M2), w(XK)M0, -w K(XA)M2/2, both w M2(Xr,r), and -w(XA)M4/2. XL, XQ and XF are differentiated as in SLD (6); no physical zero-stratum minor is deleted. |
| Haar domain / measure | No admissibility boundary on the full compact Wilson group; divergence of odd variation zero by CW (16). |
| Thermal seam | Already in d_a and in hopping/source derivatives; it is not a Haar boundary and is not a removable contact counterterm. |
| E03 contact / E05 high subtraction | Exact local contact identification / controlled high remainder. Neither implies C_a-L_W tends to zero. |

For a full E07 statement the first unresolved quantity is C_a-L_W after
the agreed mass and operator mixing subtractions, uniformly in the full
physical source completion. The seminorm in (4) controls a two-source
high piece with bounded gauge multipliers; it is not a norm on arbitrary
additional Grassmann source degrees. Additional degrees retain their
complete Gaussian factor/residual polynomial in HE §2, but (4) is not
proved for their coefficients.

## 4. Negative controls and errors that matter

**Exact original thermal seam.** On a temporal cycle, for the array f_t=1
on the fundamental interval with AP continuation,
D^c f is +1 at t=0, -1 at t=N-1, and zero elsewhere. Hence for ANY AP
current array

    -sum_t (D^c f)_t S_t = S_(N-1)-S_0 = sum_t (D^c S)_t. (5)

For S_t=s cos(pi t/N) this is -s[1+cos(pi/N)], tending to -2s.
This current time dependence occurs in the actual polynomial current:
take time-independent spatial links with nonzero clover, temporal links
identity, and lambda_t=eta cos(pi t/N), where eta is a Grassmann generator
in a nonzero column of S_0's curvature row. The script uses exact unit quaternions U1=(3/5,4/5,0,0),
U2=(5/13,0,12/13,0), U3=U0=1. The four oriented clover loops
of CW (4) give F12=(288/845)e3, with all other planes zero. Thus
gamma(F^3) gamma0 is a nonzero invertible spin matrix; choose any
nonzero column. This verifies the realization in the original current
without restricting any field in the definition of the Wilson integral.
This is a fixed-field/source-polynomial counterexample to deleting the
seam, not a claim of a nonzero interacting expectation or an E07 no-go.
The script checks (5) exactly for rational arrays and numerically for
the smooth cosine section. The sine/cosine check does not integrate links.

For this discontinuous test ||d_0,a f||=1/a. HE's sampled estimate still
applies using this supremum; the bound becomes 144 M6/6! ell^6 N^(-9/8)/g
H6(h), not (4) with a zero derivative. The density version requires smooth
tests and is not claimed here. A small high remainder can coexist with a
nonvanishing full seam carried by the retained low/subtraction pieces.

**Negative mass signed loss.** At negative m define, if Z>0,
A_N=integral exp(-S_W/g^2)|Pf(CD_W)/Pf(C)| / Z.
The same two-source high estimate has an extra A_N. It tends to zero for
fixed tests if A_N sqrt(log N) N^(-17/8)->0; this is an explicit conditional
extension, not proved on a critical trajectory. A signed two-point measure
with masses (1+epsilon)/(2epsilon), -(1-epsilon)/(2epsilon) has total mass
one and variation 1/epsilon. Taking residual values +r,-r saturates r/epsilon.
This is a counterexample to the abstract normalized-average inference,
NOT a constructed negative-mass Wilson counterexample. No sign estimate
for the actual A_N follows from this toy calculation.

**Contact multiplier.** Bounded |G| does not control QG: on SU(2), the
smooth character G_k(U)=tr(U^k)/2 has |G_k|<=1 while a left derivative
along its diagonal circle has magnitude proportional to k. Equation (4)
is about the high remainder only; using it to drop the full contact is invalid.

## 5. Reproduction and limitations

Run from repository root:

    python3 -I -B n1/research/team_20261124/e07/shaoyang_verify_weighted.py

Receipt: `shaoyang_weighted_output.json`. Standard-library CPU only.
Checks: exact AP summation by parts on multiple sizes, seam-omission
negative control, thermal Fourier multiplier and its O(a^2) error bound,
exact rational scaling exponents and signed-measure amplification. Source
hashes are verified before testing. These finite checks support the written
algebra; they do not independently certify HE's analytic theorem, measure
positivity, interacting low-energy estimates, or arbitrary-volume E07.
Independent review remains pending. No regulator change, source truncation,
GPU computation, ownership change, scientific assessment, or E07 completion.

Actual receipt: six source hashes pass; N=3,6,12,24,48,96 pass exact
AP integration by parts and seam checks. The cosine seam at N=96 is
-1.9994645874763657; the actual rational clover is 288/845. Exponents
are exactly -17/8, -9/8, -31/8. An initial checker run failed because
Python's (-1)**negative_integer converted Fraction arithmetic to float;
using integer parity restored exact rational arithmetic. This was a test
implementation defect, not a failed Wilson identity. `git diff --check`
passes. No independent reviewer is represented by this author self-check.
