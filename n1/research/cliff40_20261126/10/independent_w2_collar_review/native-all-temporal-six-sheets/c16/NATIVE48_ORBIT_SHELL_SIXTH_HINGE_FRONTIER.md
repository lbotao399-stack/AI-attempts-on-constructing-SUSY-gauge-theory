# Genuine native q hinge: continuous norm, strict nonseparable response, exact source frontier

Old right restricted system has 79 active odds, seven source marks near and three in the separate detached theta subsystem, 11 gluing interface odds fixed. Study real hinge q=(2,7,4,4), joining near x=(1,7,4,3) to detached y=(3,7,4,5), with all other 10 interface odds still original pins. Its two literal all-positive h6 fields C1=(1,7,4,4),(2,7,4,5), two private original F7 fields, and direct exponent 4ku are pinned from original geometry. This local release adds no additional phase marks and does not move either original marked field. The whole 80-odd sign is NOT claimed.

## Exact effective kernel and unchanged baseline factors

After q Haar integration the effective hinge K(x,y;k)=∫W(q;k) F6(x,q;k) F6(q,y;k)dq, where W includes both actual private F7 sites and direct factor. Before release, each separated old subsystem contains its respective fixed q=e0 unary F7 at contact. To formulate true new physical partition, divide those two source-free unaries out of each side and insert **one** joint K(x,y). The previously fixed-only private hinge factors are s-independent scalars; they do not affect normalized mixed response. Do not multiply old79 absolute partition by raw K without compensating those fixed factors.

For exact pair norm, calculate l0 continuous monopole coefficient C0 in degree24 per endpoint using the same positive Bernstein construction as RE69, with physical 25×25 local contraction. Compare coefficients to original pinned shape f7(x)f7(y), normalized at both u=v=−1. All Bernstein coefficients of pinned profile positive; their weighted pointwise sum proves exact continuous normalized monopole enclosure [.9667,1.000001] (finite polynomial inward interval plus explicit tiny model pad). Full pair K relative to this same normalized pinned shape, at arbitrary radii and relative angle, is bounded [.944817429283,1.022637384193]. Angular envelope combines both true h6 factors' positive spectral bounds with same radial normalization, uniform relative monopole remainder .022636361557. This is a size bound, not an assertion that the tails are small enough to prove a mixed sign.

## Independent physical rectangle rejects small rank-one transport

At endpoint scalar u=v=3/5 and imaginary directions each ± along the original source axis, q integration gives plus/minus kernels K+ and K− according to same/opposite orientation. They are real original held contexts, not arbitrary approximate fields. Resolve exact outside radial tensor with 125/131 independent Cheb-II, eleven finite Legendre modes and explicit positive analytic Taylor and angular remainders. Each radial channel plus k repeats; all 22 windows agree. Finite degree at q ≤145 (+one for k), well under each exact rule. The gap is assembled from actual signed spectral channels and its narrow interval not inferred by an unbounded subtraction.

- w=(K+−K−)/(K++K−) in [.000875864227,.000875864228].
- log(K++ K-- /(K+- K-+))=4 atanh(w) in [.003503457804,.003503457805].
- Its physical k derivative in [.005574845571,.005574845677]; the harmless local +4 score shift cancels.

If any positive separable product G(x)H(y) approximates K across this rectangle with |K/(GH)−1|≤epsilon, its log cross-ratio must vanish, bounding observed odds by ((1+epsilon)/(1−epsilon))². Therefore epsilon≥w. Adjusting either old radial field cannot fix that strict angular obstacle. A value-only transport using the previous generic raw score envelope would have just the E*(M²+M)*epsilon term at least 162.7 for E=1689, M=10, versus old79 strict upper gap 5.1517. This is a precise failure of that *certificate method*, not a lower bound on the actual physical mixed correction. No old79 entries are modified.

## Exact low-dimensional frontier for all original six jets: l≤2, not scalar only

On the detached subtree all exterior axes remain e0, including the previous held hinge e0. After dividing out its source-free old unary, the exact conditional detached payload at contact y transforms covariantly in original SO3. Its value/k are angular l=0; s/ks transform as a vector and carry only l=1; ss/kss transform by a symmetric pair of source direction, hence l=0 and 2 only. This is a statement about actual jets at s=0, not a smallness approximation. The hinge is unmarked SO3 central, diagonal in l,m. Old near external pins are collinear; the shared source selects axial m=0. Thus **only l=0,1,2 contribute to any six-jet closure**, even with all genuine near internal physics retained. Higher angular l can be eliminated exactly for these derivative orders, not by a cutoff.

The detached dipole is genuinely nonzero, though its old global first derivative vanishes. Actual marked odd (3,6,5,5) has unary source tuple (7,1,3,+1), so its first angular weight is positive radial factor times a·n_mark. This site connects to detached contact y through the literal all-positive h6 C1=(3,6,4,5). With external e0, every source-free angular factor has a nonnegative power-series in its adjacent directions' dot product, by positive F coefficients and g0≥0; restored even links use positive exp series. Expand Cartesian components and integrate on S²: odd component moments vanish, surviving even moments are nonnegative. Keep the strictly positive single-dot term on the actual one-edge marked-to-contact path and zero-order terms elsewhere. The detached s-weighted y dipole moment is strictly positive, also with after-dividing unary radial weights. Hence the mixed source gate cannot discard l=1 on grounds of the detached global s=0.

For a direct implementation, use radial Bernstein projected values A_{l,i}(k,s), B_{l,j}(k,s) on original near and detached contact after removing fixed F7. Project against r^l B_i((u+1)/2)P_l(axis·n), with l=0,1,2; raw derivative and k dual of each original payload are coupled. Finite positive F truncation at p=24 gives effective K_l coefficients C_{l,ij}, with radial degree ≤24−l after removing both r^l factors. Value and source order b≤2 then close by sum over l,i,j of (2l+1) C_{l,ij} times the Leibniz-convolved A/B s-jet, with full k derivative through C,A,B. For Z_ss this includes the real term 2 A_s(l=1) B_s(l=1), and both l=0/2 from detached ss times the near base. Global old log_kss only contains no-contact marginals; it cannot reconstruct these transverse six-jet endpoint payloads. This is the exact remaining frontier, not proof that the actual 80th release must fail.

## Replay

    for n in 125 131; do
      python3 native48_orbit_shell_sixth_hinge_data.py "$n" > "native48_orbit_shell_sixth_hinge_geom_$n.json"
    done
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_hinge.cpp -o /tmp/c16-sixth-hinge
    for n in 125 131; do
      /usr/bin/time -l /tmp/c16-sixth-hinge "native48_orbit_shell_sixth_hinge_input_$n.txt" > "native48_orbit_shell_sixth_hinge_raw_$n.csv" 2>"native48_orbit_shell_sixth_hinge_raw_$n.log"
    done
    python3 native48_orbit_shell_sixth_hinge_exact.py > native48_orbit_shell_sixth_hinge_exact.json

Deps: original scoped C1 and native phases, actual prior 79 geometry and sign receipt, interval routines and verified Cheb-II nodes, previous positive h6 ratios. CPU only; no GPU/sampling/Git/publication.
