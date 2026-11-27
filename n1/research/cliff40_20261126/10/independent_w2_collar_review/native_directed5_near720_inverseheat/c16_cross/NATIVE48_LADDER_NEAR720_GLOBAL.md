# Strict global-k mixed derivative for the original near scalar endpoint

Reuse the positive degree-19 720-point rule and pinned source roster from NATIVE48_LADDER_NEAR720_CROSS.md. Keep all 40 original near stars, 4 true cross rungs, 6 literal source directions including the 3 active free even sites, and scalar N16 endpoint slots. The only mathematical change from the crossing tag is that k now scales ALL 40 original integrated-star exponents and both N16 right radial boundary coefficients. All odd source derivatives vanish by the same exact conjugation reflection. The far arc, nonscalar outgoing near blocks and whole closed Ward average are not scaled/included by this computation.

The driver native48_ladder_near720_global.cpp keeps every k jet in all unary, rail and rung factors when no extra argument is passed. It also keeps R0_k in the final boundary multiplications (omitting this would falsely mimic a near-only unweighted k score). Same exact unit nodes, positive weights, original signed topology and independently protected interval contractions. The first, second s-derivative coefficient and s-odd intervals in the new global receipt exactly match the separate cross-only raw receipt, as they must at the same base k=1. New global k and s²k coefficients differ.

720-node directed atomic results:
- ∂k log(RPL)00 ∈ [228.40987891,228.40987896].
- ∂s² log(RPL)00 ∈ [−2.29744778,−2.29744777].
- ∂k∂s² log(RPL)00 ∈ [−2.53303083,−2.53303058].

Apply the exact same-law transport, now using |raw exponent k score|≤352 after adding 4 genuine auxiliary-boundary odd stars, h_k equal to the physical local field, h_sk=h_s, h_ssk=h_ss, field caps 6/8 and the three original source-active sites. Nonnegative product-jet traversal and raw covariance formulas are as in the two predecessor notes. The global unnormalized mixed error budget is chiefly the range bound on the third cumulant (.002619803), Cov(G_ss,B) (.002550200), and 2 Cov(G_s X,B) (.002509840). The boundary replacement also changes k now: use relative |H−1|≤1e−10 and |H_k|≤5e−9 in each of the two original full auxiliary laws and prove both combined mixed errors are <4e−6, explicitly asserted by the replay. Entire directed mixed transport error <.009458610. Reflection and the strict positive scalar normalization remain valid throughout.

True Haar results at k=1,s=0:
- ∂k log(RPL)00 ∈ [228.40980612,228.40995175].
- ∂s² log(RPL)00 ∈ [−2.29746988,−2.29742568].
- **∂k∂s² log(RPL)00 ∈ [−2.54248944,−2.52357197]**, strict negative.

There is a same-base derivative decomposition: global derivative = four-cross-rung tag derivative plus all remaining star and right-endpoint contributions, by linearity of the common first k variation before taking the two s derivatives. Subtracting the separately directed four-rung interval [−.01093466,−.00909575] gives non-crossing+boundary mixed contribution [−2.53339369,−2.51263731]. Do not interpret the tag as an independent near marginal or a far-loop effect.

Replay on Mac:
```sh
python3 native48_ladder_720cell.py > native48_ladder_720_cert.json
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_ladder_near720_global.cpp -o /tmp/c16near720global
/usr/bin/time -l /tmp/c16near720global native48_ladder_720_nodes.txt native48_ladder_discrete_input.txt > native48_ladder_near_global720.jsonl 2> native48_ladder_near_global720.log
python3 native48_ladder_near720_global_Haar_jets.py > native48_ladder_near720_global_Haar_jets.json
```
Measured 29.05 s wall / 28.60 s user; max RSS 833,830,912 bytes, one Mac CPU. The numerical and global transport artifacts are only scalar near evidence; no whole-ladder mixed certification, no samples/GPU/Git/publication.
