# Original N6 opposite faces with two true bridge pairs: 52 retained labels

This is the requested two-pair extension of c15_n6_opposite_faces_single_bridge.md, at the same genuine fixed N6 defect and 58 frame classes, z=1, all retained terminals I. Edge-count correction: a pair is exactly two separately labelled positive edges on coarse N2. Therefore two pairs on top of two 24-label faces give **24+24+4=52** retained, not 54; 54 would be three pairs. Leave six other bridge pairs (12 original labels) truly full probability-Haar marginalized, never evaluate them at identity. No physical fine integration, mark solver, full 64-edge result or Calendar.

## Topology-specific cost reset

Pick adjacent two boundary sites on each face: left IDs (0,2), right IDs (1,3), same across axis3. Because the two untouched boundary sites are adjacent, the verified face order rotated by xor12 leaves exactly them last without increasing width beyond 3; only six internal sites are eliminated per face. This gives two exact boundary dual matrices A_{ik},B_{jl}, each 58² entries including both original boundary priors. Both directed factors on each retained bridge pair are precombined in the native dual semiring, yielding C_{ij},D_{kl}, not averaged or dropped. Every original label still contributes its corresponding normalized noise scale and score.

Exact joint dual contraction
  Σ_{i,k,j,l} A_{ik}⊗B_{jl}⊗C_{ij}⊗D_{kl}
is computed by two successive local mode products T_{il}=Σ_j C_{ij}⊗B_{jl}, U_{ik}=Σ_l T_{il}⊗D_{kl}, then Σ_{i,k} A_{ik}⊗U_{ik}. This is 2·58³+58²=393,588 cross-mode rows instead of 58⁴=11,316,496 naive cross rows. Test coded also compares restricted actual two-class subproblem by explicit four-index enumeration and certificate overlap. Each authentic face still has 56,777,592 bounded candidate rows and width3; its memory peak is streamed, boundary storage 3,364 points per face. Proof/solver on exact fixed-U face priors, weighted atom tables with actual Best/fallback, fixed-point integer enclosures and Z=(2I1) contact as before; the report restores ((eZ)/8)^52 and subtracts 52 mW from the raw score jet. Correct join keeps correlations across its two boundary sites; separately normalizing each site's posterior would be wrong.

## Bounded Mac replay

Preflight <30 seconds plausibly from validated one-bridge timings, two boundary buckets and only ~0.4m Python cross rows. Actual driver enforces total 30-second alarm and per-subprocess remaining budget, no retry after timeout. Mac normalized run exit0: prep 3.75s/2.39s, face contractions 3.75s/3.76s, total 15.35s. Exact outward joined outputs:
- W ∈ [60340866808540406115.300165454407,60340866808814536502.507106033909].
- W_z ∈ [2383259083302530146377.123034713589,2383259083315162110498.156410732491].
- W_z/W ∈ [39.496600054714,39.496600055104].
These are conditional fixed-U original unlifted likelihood/jet factors, applicable as multipliers to existing fine-only raw cofactors without changing mark support. No Ward point values, global E05 evidence or all-bridge inference.

Replay python3 -I -B verify_c15_n6_opposite_faces_two_bridges.py. Driver SHA 8fd1915343f01c3a52103e1d640c0910e64eefb0faa2957c4d965d19b8f34490, bounded C++ c15_n6_face_boundary_pair.cpp SHA f2cf94f561bd80ce9b79a8a8bca6177d89e2e49bae4cd24166faaeb6035f0a1c. Three-pair/54-label or full64 runs not started: third boundary dimension would raise cross work to 3·58⁴+58³ (~34.1m) in this implementation, above the allowed extrapolated Python budget; further compiled plan needed for that alternative. No samples/Git.
