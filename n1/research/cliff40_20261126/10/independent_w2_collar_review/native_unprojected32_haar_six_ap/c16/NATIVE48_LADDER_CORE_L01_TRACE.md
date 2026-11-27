# Actual 545-state far coefficient block and directed excursion trace

Input geometry: same exact native C16 laminated ring pair pinned outside +e0; far internal site W has three h7 unaries per rail and the h6 crossing rung. This work computes the entire l=0/1 submatrix of the actual N16 RWL far operator, not a fitted mode. 289 scalar states and 256 first matched mode states, retaining 545 total, so 297025 entries of value and k derivative. Output row order l,m_t,m_s and column order l′,a_t,a_s; each tuple contains four native little-endian IEEE binary64 directed ends with fixed central normalization from Z00(k=1). The analytic tail enclosures are applied in the trace driver (raw binary alone not the final enclosure). Normalized conditional angular basis phi_l=sqrt(2l+1)P_l(z); both off-diagonal core entries independently overlap sqrt(3) times prior exact rational output after common anchor normalization. For row 0 and col 289, pre-pad ends [0.014186765755076491,0.014186765755081320]; row 289 col 0 [8.70289514988610e−5,8.702895149889016e−5].

## Assembly certification
For l=0,1, peel r^l off each radial right factor V_l and left moment. Each retained angular displacement power has p≥l and parity p−l even. For each block l,l′, exact angular average of F(A+2r_u r_v z) against phi_l phi_l′ gives integrated z monomial 0 or 1/(p+l+l′+1). Its radial r_u^(p+l+l′) r_v^(p+l+l′) powers are even and folded into G. Radial degree per coordinate ≤(30−l)+(16−l′)+54+(18+l+l′)=118. Same validated 60-node outward Chebyshev-II exactness through degree119. Separable T G T^T uses real G, never breaks the crossing rung into independent marginals. In case l=1 the peeled right factor absorption for any retained p is bounded by 2^p(1−v²)^((p−1)/2); expanding the left radical remainder gives absolute coefficient sum bounded by (2sqrt(2))^p, so the earlier 67-argument and V0-based 100/1700 tail witnesses still apply. Relative angular |phi_l phi_l′|≤3; apply three times prior l0 value/k tail pads, i.e. 1.2e−9, 1.5e−7 for other entries (4e−10,5e−8 for 00 block). Common normalization and first jet derivative as before; no claim about l≥2.

## Genuine repeated far transfer, closed with identity
Compute interval tr(B^12) with B normalized as above. B includes all four l=0/1 blocks. X is the same B with only scalar block, retaining native W coupling in that block. This closes the homogeneous far transfer on itself with the identity boundary; it is NOT the near P boundary nor the actual full 32-spin mixed response. The same original far coefficient occurs 12 times in the real long arc, so this is a physical reduced trace benchmark, not an arbitrary matrix.

For independent value/k score computation multiply dual matrices with a plain IEEE binary64 reference kernel at n≤545, round-to-nearest, explicit mult/add and no FMA/fast-math. Absolute matrix midpoint rounding error ≤gamma_(2n)|A||B|+underflow floor (gamma_(2n)<2e−12). Bound interval radii by |A|R_B+R_A(|B|+R_B), plus midpoint rounding; the nonnegative reference products get separate upward inflation and additive 1e−295 underflow pad. Addition, trace, quotient and subtraction use directed outward values. Binary loading endpoints are widened using nextafter and robust physical tail pads. This is independent of undocumented BLAS arithmetic.

Paired excursion: embed X in full space with zeros on all other blocks. Let E=B−X using exact zero shared block (not interval subtraction of duplicated uncertain X). For powers U_m=X^m and D_m=B^m−X^m, use D_(m+n)=U_m D_n+D_m U_n+D_m D_n, lifting into first-jet dual arithmetic. This computes trace increments without uncorrelated subtraction of two huge intervals. Then k-log-score shift is (trace D′_12 − [∂k log tr X^12] trace D_12)/tr B^12.

Results:
- tr(B^12)/tr(X^12) in [1.0000057191655,1.0000058469932].
- tr D12 in [1064574.0736065,1064763.0378281].
- Shift of log-k score (meaning change of ∂_k log tr due to l=1) in [+6.45437585e−6,+8.20604759e−6]. The naive separate subtraction crossed zero, [−1.0172e−4,+1.1638e−4]; paired recurrence is decisive.
- Repeated proxy reference score tr(X^12) k log derivative in [824.1355214672,824.1356296345]. Time ~5.18 s for all interval trace products on one Mac CPU after core assembly.

Replay:
```sh
python3 native48_ladder_core_nodes.py > native48_ladder_core_nodes.txt
clang++ -O2 -ffp-contract=off -std=c++17 native48_ladder_core_l01.cpp -o /tmp/c16corel01
/tmp/c16corel01 native48_ladder_core_nodes.txt native48_ladder_core_l01_raw.bin
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_far_trace.cpp -o /tmp/c16fartrace
/tmp/c16fartrace native48_ladder_core_l01_raw.bin
```
No samples, GPU, publication, or whole-ladder Ward sign claim.
