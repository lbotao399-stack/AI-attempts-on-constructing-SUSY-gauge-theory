# Strict true-Haar mixed derivative for the original near four-crossing tag

At real k=1,s=0 and scalar N16 endpoint slots, in the original near RPL00 containing all 40 native stars, all 6 source links (3 active on distinct free even spins), and the 4 genuine crossing rungs, scale only those four crossings by t, evaluated at t=1. Opposite s-odd jets vanish by exact conjugation reflection. One directed interval certifies
  ∂_t∂_s² log(RPL)00 ∈ [−0.01093466,−0.00909575].
It is strictly negative. This is neither the entire closed 32-spin project nor the global k derivative. The tagged perturbation does not scale any noncrossing star, far endpoint factor, or constant. First-rung tag log score is [20.07500382,20.07502531], and s curvature [−2.29746988,−2.29742568]. No branch of the physical Hamiltonian has been replaced by an independent source ring.

## Positive, finite exact degree-19 rule

Let B be the 120 unit quaternions of the 600-cell. The exact Q(sqrt5) replay enumerates all 14,400 products and verifies group closure, giving the binary icosahedral finite subgroup of SU(2). With g=(1+i)/sqrt2, enumerate exact tuples of BgB: 600 distinct quaternions, each attained 24 times. Use uniform B with total weight 5/21 and uniform BgB with total weight 16/21, so each algebraic node receives respectively 1/504 or 2/1575. Weights and geometry remain positive.

SU(2) dimension-(n+1) unitary matrix coefficients span the degree-n harmonic space on S³ and carry the character U_n of the real quaternion coordinate. The B Fourier matrix is the orthogonal projector P onto fixed vectors. The double-coset Fourier matrix is P D_n(g) P. At all nonconstant degrees below 20, P has rank zero except degree 12, where rank one and the double-coset character is exactly −5/16. The proposed convex weights give 5/21+(16/21)(−5/16)=0, annihilating the entire rank-one block, not merely its trace. Central antipodal symmetry removes all odd n. The exact algebraic replay scans h≤40 and verifies rank 0 or 1 at each h (n≥42 no claim; use trivial bound). Thus spherical polynomial degree 19 is exact. Degree 20 has nonzero integrated character 17/28, so no higher exactness is presumed. Conjugation by the unit axis quaternion e2∈B leaves both measures invariant and maps s to −s on actual signed geometry.

For the normalized addition theorem kernel U_n(q·p)/(n+1), the integrated PSD Gram diagonal rms_n is the Hilbert–Schmidt norm of the Fourier matrix divided by sqrt(n+1). Through n=40 it is exactly |trace|/sqrt(n+1), because of rank ≤1. Subsequent modes bound rms≤1. The exact checker emits rational majorants for complex vector discs and differentiated D/U to order 3, using this sparse actual spectrum in the same proof as NATIVE48_LADDER_NEAR_HAAR_JETS.md. In particular the relative exp error is <2.575e−8 for field cap 8 and <2.926e−10 for cap 6. Exact native geometry rederives the eight wire capacities and all three active s sites (8,8,6), plus two h6 near-right endpoints as appropriate; the resulting correction g≥.99999984494.

## Actual contraction and error transport

The near solver ingests the signed native 176-star roster, selects the exact 40 near factors at phases 15→0→1→2, validates the six marks and four crossings, and uses all 720 exact algebraic atom coordinates with outward sqrt. The six Taylor coefficients of F use bounded degree24 tails in all derivatives, exactly as prior directed near solver. Original pair-axis couplings remain coupled diagonals at all four sites. Contract the physical rail Kronecker actions by directed interval midpoint/radius propagation across the two 720×720 array axes. The ordinary reference product has no FMA and n≤720, gamma_(2n)<2e−12, adding a separate underflow floor; signed jet matrices are not converted to unsigned scores.

Directed 720-rule finite mixed score was [−0.01001522,−0.01001519]. The same-law auxiliary difference g=E_Haar Π_i(1+ε_i) undergoes the actual cross-tag covariance differentiation of previous proof. This retains three source-active sites and h_t≤1 (cross tag), with no direct supports in h_st or h_sst. Fixed scalar near cross score bound |B|≤32, mark-moment range [-6,42], same positive normalizer. Total mixed transport pad <0.00091944, including both N16/real-v0 endpoint conversions; the conversions are s and cross-tag independent with value error <1e−10, so their per-law mixed covariance bound is <2e−6 and the pad 4e−6 covers both. No finite-atom sign is used absent the true Haar transport pad. True interval does not cross zero.

Replay:
```sh
python3 native48_ladder_720cell.py > native48_ladder_720_cert.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_near720.cpp -o /tmp/c16near720
/tmp/c16near720 native48_ladder_720_nodes.txt native48_ladder_discrete_input.txt > native48_ladder_near_cross720.jsonl
python3 native48_ladder_near720_Haar_jets.py > native48_ladder_near720_Haar_jets.json
```
Mac-only CPU run; no publication or sampling. The full near matrix and the complete mixed-response certification are open.
