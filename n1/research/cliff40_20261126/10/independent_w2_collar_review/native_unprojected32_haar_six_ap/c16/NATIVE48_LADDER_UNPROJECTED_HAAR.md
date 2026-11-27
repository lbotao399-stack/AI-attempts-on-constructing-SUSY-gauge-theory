# Original unprojected native 32-retained-spin frozen ladder: strict true Haar mixed response

Fixed the original two 16-site retained rings, all other retained spins +e0, all 176 original physical odd-star factors (96 unary,64 rail horizontally shared,16 real crossed rungs), six original source marks at the common real axial perturbation. For the full unprojected real Haar integral on these 32 spins at k=1, s=0 the global mixed derivative is strictly negative:
**∂k∂s² log Z ∈ [−2.7094991743,−2.4135327981]**.
The strict final interval includes *all* diagonal matched l≥4 sectors and *all* total-diagonal nonsinglets by directed error bounds; it does not extrapolate the frozen conditional to the full 48→16 original orbit with 85 source marks, full score proof, or an independently varied external law.

## Stronger angular coefficients for the actual h6 rail pair

With fixed radial u,v, each far rail pair H(g)=F(g)^2, g=A+Bz with B=2 sqrt(1−u²)sqrt(1−v²), |B|≤2. F is original positive sphere integral of exp(√g x); use native H Taylor derivative bound H_g^(l)/H≤binom(2l+2,l+1)/(4^l(l+2)!). For k derivative of H give the same bound times 16+2l, from two original sphere factors and |field|≤8. Rodrigues formula for P_l followed by l integrations by parts gives absolute coeff bound B^l/(2^l l!) times the derivative expectation with weight (1−z²)^l. Relative to angular scalar lambda0, its remaining ratio E[(1−z²)^l H]/EH ≤ uniform E[(1−z²)^l], because the even part of H(A+Bz) is increasing with |z| (positive coefficients in z²) while weight decreases. Uniform moment =4^l(l!)²/(2l+1)!. Thus native exact rail bound γ_l=2/[(l+2)((l+1)!)²] (l≥1), including 1/6,1/72,1/1440,1/43200; derivative eigenvalue ratio |lambda_l,k|/lambda0≤(16+2l)γ_l. Scalar bounds 1 and 16 as before.

For the matched diagonal singlet horizontal pair, pointwise normalized value floor 1−Σ_(l≥1)(2l+1)γ_l²>.9. Tail l≥4 per link bounded via Σ_(l≥4)(2l+1)γ_l² /floor and raw k analog with weight 32+4l. Ratios between successive tail terms decay monotonically using γ_(l+1)/γ_l=1/[(l+2)(l+3)]; exact positive series truncated at 14 with doubled last term. Transport all 13 far links in product relative jets before integrating any near measure. Also restore N16 radial factor by earlier uniform exact analytic rail approximations and native positivity, and restore total diagonal nonsinglets with prior independently pointwise angular smoothing: relative value τ=4.247e−7, relative k ζ=6.973e−4. Those pointwise far kernel estimates apply unchanged with 720 positive rule on nearby spins; no SO3 invariance of that atomic rule is assumed.

## Directed 966-state computation

Keep matched l=0,1,2,3 on far; radial rank Σ_(l=0)^3(17−l)²=966. Build actual fully coupled RWL from the N16 coefficient basis, original h6 rungs and h7 unaries, Legendre polynomials including all 16 l/l′ blocks, 60 outward Chebyshev-II nodes (maximum degree 118 per coordinate after parity). All 297025 prior l0/1 directed coefficients independently overlap on both value and k, max center discrepancy <2.85e−14. Correlated Schur pivot joins as prior all-state proof with updated angular basis bounds; at 12 far powers the absolute residual normalized raw s²k against all true endpoint functions is <9.382e−22. Exact Gaussian, Taylor, serialization and arithmetic budgets use old exact valid uniform values scaled by max |phi_l phi_l′|≤7, gamma_(2n)<2e−12 for n≤966. Higher l near endpoint evaluation uses correct polynomial in spatial dot and radial squared (legal r_u^l r_v^l P_l), does not divide at poles.

Compute actual all-state weighted near as u^T P v, preserving all 40 exact signed near stars, global k jets of both endpoint functions and far pivot log k; all 966 radial/angle basis weights. Near cubature hybrid N16 mixed interval [−2.5618817268,−2.5611504478]. Restore radial exact inside l≤3; then all matched singlets; then all diagonal nonsinglets. Intermediate unprojected positive true hybrid mixed [−2.6304793221,−2.4925527984], Haar on all far spins and exact 720-node rule on eight near spins. This order avoids any signed aux endpoint reference for final pure Haar transfer.

## True positive unprojected hybrid → true positive unprojected Haar

Use all 176 original sphere expectations F as auxiliary spins in the two laws. Once all odd auxiliaries and far retained spins are fixed, each of the eight near retained spins enters only linearly in the exponent (all physical degree8 after two endpoint links are restored). The same six source marks from fixed input give exactly three active free near-even perturbation fields and three fixed-only ones. All normalized conditional directional exponential quadrature jet errors use the exact positive degree19 720-rule proof, with h_k≤8, h_s/h_ss/h_sk/h_ssk≤1 on active fields. No signed weights remain. Positive reference derivative combinations of global exponent use 176×8=1408 as global raw k score cap; jet caps (1,6,21,1408,8454,29607). Apply outright original joint auxiliary norm bound to g=Π(1+ε)−1. Rapidity of quadrature transport follows from exact complex spectral check; near-only 720 correction must not be substituted for Haar by convergence alone. Reflection gives zero odd s jets under true unprojected Haar and under valid hybrid before quotient.

The exact replay reports matched l≥4, nonsinglet, radial and cubature raw pads separately. Normalize all raw derivatives at one positive Z base at each step and evaluate 2(C−BK) for raw half-ss and half-ssk B,C and first k score K. True unprojected Haar results: ss [−2.3415036486,−2.3413985167]; k [1056.1308285976,1056.1349249957]; mixed interval as above. No physical rotation sector excluded in final, but ALL spins outside the frozen 32-spin retained set still fixed.

## Replay from shared Mac sealed input directory

Prerequisites: exact 720 node generator/receipt from prior note, exact radial core 60-node generator, original roster native48_ladder_discrete_input.txt (same pin), and earlier scalar-720 raw global receipt for weighted/scalar interval check. Also prior degree19 Fourier/cubature rational script.

```sh
python3 native48_ladder_720cell.py > native48_ladder_720_cert.json
python3 native48_ladder_core_nodes.py > native48_ladder_core_nodes.txt
clang++ -O2 -ffp-contract=off -std=c++17 native48_ladder_core_l03.cpp -o /tmp/c16corel03
/tmp/c16corel03 native48_ladder_core_nodes.txt native48_ladder_core_l03_raw.bin
clang++ -w -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_far_schur_l03.cpp -o /tmp/c16farschur03
/tmp/c16farschur03 native48_ladder_core_l03_raw.bin native48_ladder_far_schur_l03_defect12.bin native48_ladder_far_schur_l03_vectors12.csv
python3 native48_ladder_far_schur_l03_residual.py > native48_ladder_far_schur_l03_residual.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_near720_l03.cpp -o /tmp/c16near720l03
/tmp/c16near720l03 native48_ladder_720_nodes.txt native48_ladder_discrete_input.txt native48_ladder_far_schur_l03_vectors12.csv > native48_ladder_near_l03_720.jsonl
python3 native48_ladder_unprojected_Haar.py > native48_ladder_unprojected_Haar.json
```

Mac single CPU measured core 1.60 s, correlation-preserving Schur 7.18 s, full near weighted 31.85 s/869,924,864 peak RSS. No experiment sampling/GPU/production/publish.
