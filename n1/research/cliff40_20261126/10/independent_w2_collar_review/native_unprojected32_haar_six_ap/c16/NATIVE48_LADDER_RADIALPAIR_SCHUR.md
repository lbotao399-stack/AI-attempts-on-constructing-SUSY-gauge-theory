# Strongest far offdiagonal radial probe; paired all-state Schur remainder

From the fully directed regenerated A^12 of all 545 matched l≤1 far states, compare absolute intervals of every offdiagonal chart coordinate. Largest unique coefficient is (l0,m_t=m_s=1) row to (l0,m_t=m_s=0) column, i=18,j=0, with positive lower 50,884,072,119.720604 and upper 50,884,075,012.16027. Every other offdiagonal upper ≤36,768,453,455.02885. Both slots are even under actual far rail exchange. This is a fixed pinned chart diagnostic, not a spectral basis-independent statement.

## Genuine radial near 2×2 matching block

Use the full actual marked 40-factor near P and degree19 720-node source rule, replacing only the two endpoint modes from the prior angular corner with radial l0,m_t=m_s=1 at the second slot. At the right the L1 monomial is u_t u_s. At the left the R1 modes are derivatives in the *left radial argument* of the corresponding angular full horizontal scalar coefficient at u=0, first approximate projection at N16, with exact p-even n=p+1 terms. For comparison to the physical angular kernel, the omitted coefficient-only Taylor tail is bounded by B Σ_(n odd≥17) H^(n)(A) C^(n−1)/n!, B≤14, C≤2, relative to scalar λ0≥H(A) (and for k derivative multiply 16+2n). This is strictly smaller than the old conservative unweighted radial tail; numerical Bessel truncation j≥31 uses explicit coefficients B j H_j 52^(j−1) and their 2j k weights, safely padded 1e−15,1e−13. Then use the positive auxiliary Haar exponential representation and derive the two actual boundary first-radial insertions (each is k times a sum of two auxiliary real coordinates). The product has |K|≤4 and |K_k|≤8. The right insertion via conditional mean m_{A,0} m_{B,0} has absolute bounds according to the already validated freeze/720 signed Cauchy fourth-order rule. No independent-source approximation. Both branches undergo the exact signed raw-jet comparison to the common scalar normalizer, with honest endpoint coefficient pads.

Use the actual propagated four far entries from all 545 interior states and corresponding 2×2 near corner. Its value correction relative to scalar is [3.628616850807,3.628620173961] (well beyond a perturbatively tiny relative value). Nevertheless its mixed log increment is [−.196820822376,+.157101381423]; total Haar near/projected far corner returns [−2.739310262376,−2.366470588577], strictly negative. This is proof only for those four trace terms, not discarded radial/odd entries. Mac near replay 45.06 s wall, max RSS 842203136 B, one CPU.

## Certified far rank-one defect, all 545 states

Independently of the selected corner, pivot every far power on its genuine positive 00 entry. Write X/a_X=[1,u_X;v_X,v_Xu_X+E_X]. For product XY let ζ=1+u_X v_Y. Then exact normalized results are
u_XY=u_Y+(u_X E_Y)/ζ,
v_XY=v_X+(E_X v_Y)/ζ,
E_XY=[E_X E_Y−(E_X v_Y)(u_X E_Y)/ζ]/ζ.
This follows from left and right block Gauss elimination; no factorization premise that residual is approximately zero. The log derivative of pivot is the sum of two previous log derivatives and ζ_k/ζ. Preserve all arrows in first k dual arithmetic with the same componentwise outward matrix reference. Positivity of every pivot and ζ tested before division. Square to 2,4,8 then combine 8+4=12, preserving correlation of the dominant rank-one component and avoiding independent large subtraction. Output E_XY value and raw E-k units divided by fixed pivot at k=1; it returns derivative of normalized E plus log-pivot derivative times E. All 544² nonpivot defect boxes intersect the direct independent dense argument. Exact pivot row and column E pass through as zero.

For every real near endpoint basis weight, take absolute Taylor coefficients of its peeled radial projection per rail. The geometric factors B≤14 and C/r_v≤2 give uniform per-coordinate V_l,m/λ0 values via sum of H_(n)(A) binomial/Legendre coefficient majorants, and k analog with 16+2n. Multiply two rails and the actual |sqrt(3)P1|≤7/4 when l=1. Use original 40-star positive near integrand and all six mark raw bounds, with near-only |k exponent|≤320; add right radial score separately, never mix sign conventions. Then sum |Eij| times correct left/right coefficient majorants for every one of 545 matching-endpoint degrees, not only selected corner. The lost contraction compared to exact rank-one outer boundary forms obeys
- abs value <3.543e−26,
- abs raw s² coefficient <7.439e−25,
- abs raw k coefficient <4.176e−23,
- abs raw s²k coefficient <8.783e−22,
each normalized by exact far A^12_00 and actual near P00 at base. This is a bound on the entire near-contracted defect of the l≤1 far power and uses true Haar near pointwise bound, but it does not evaluate the remaining rank-one boundary weighted near integral or bound omitted l≥2. Dense separate subtraction had raw mixed error 25.95 in the same units. Max individual normalized defect value <1.432e−29; paired recurrence ~1.50s wall max RSS 87.95 MB.

Next: evaluate u^T (R P L) v with u,v in far_schur_vectors12.csv. That is rank-one in endpoint weights, not independent rings, and it grows no near angular cut rank. Existing 720 directed integrator can apply the two weighted 545-term endpoint functions with no separate near basis matrix. Need *independent* Haar transport for these two high-degree polynomials, or prove hybrid-law far approximation plus global auxiliary transport; arbitrary use of scalar 720 correction does not apply.

Replay:
```sh
clang++ -w -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_far_power_export.cpp -o /tmp/c16farpa
/tmp/c16farpa native48_ladder_core_l01_raw.bin
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_near720_radialpair.cpp -o /tmp/c16near720rp
/usr/bin/time -l /tmp/c16near720rp native48_ladder_720_nodes.txt native48_ladder_discrete_input.txt > native48_ladder_near_radialpair720.jsonl 2>native48_ladder_near_radialpair720.log
python3 native48_ladder_radialpair_Haar.py > native48_ladder_radialpair_Haar.json
clang++ -w -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_far_schur_power.cpp -o /tmp/c16farschur
/tmp/c16farschur native48_ladder_core_l01_raw.bin native48_ladder_far_schur_defect12.bin native48_ladder_far_schur_vectors12.csv
python3 native48_ladder_far_pivot_residual.py --schur > native48_ladder_far_schur_residual.json
```
The radial corner CSV is extracted from far_power12 via binary record little-endian 4 doubles per entry, row/column indices 0 and 18. Outputs not published; no GPU or samples.
