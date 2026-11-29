# Minimal flat W4 range-three repair, through vector degree five

Pins: W4 source eq.(4), forward convention eq.(8a)/(13), at commit 7149adc7a1d6f8c3618a2a1350f8f26f76af1090, blob c045b3de441d0ef35dae4a8c07339cdd7f517cb5. Native Taylor derivation at packet/range-two-obstruction.md SHA256 0025895c87606d0668cc1fad721ca25501b98286379cd2f03bf3e78a0e3ebce4. This is the flat massless z=1 vector channel, not W5 matching or C14 closure.

For each direction j define x=p_j and C_k=1−cos p_k. With W4 convention iγ_j times a real odd-in-j vector, take
```
B3_j(p) = (1/60) sin(p_j) Σ_{k<l, k,l≠j} C_k C_l.
```
Then its true Taylor leading term is Σ_{k<l}(p_j p_k² p_l²)/240, exactly the full hypercubic orbit of the three-axis fifth-order W4 coefficient. It leaves **all** terms of degree ≤4 unchanged; also it vanishes identically on **any at-most-two-axis slice**, not just the coordinate axes. The bracket uses the orbit with Fourier displacements ±e_j±e_k±e_l, with lower-face inclusion-exclusion counterterms; total ℓ1 range is exactly 3, which is minimal by the prior range-two impossibility. The raw support-three orbit on its own projects to a single vector covariance shape sin(p_j) cos(p_k) cos(p_l) for each unordered transverse pair: reflection requires odd j and even k,l; coordinate permutations force each term coefficient equal. This raw orbit would also shift axial and lower moments. The counterterms cancel those shifts and do not introduce additional independent coefficient choices in this block.

An explicit vector stencil through **all** degree five in flat W4 can be reached with two range-three pieces. Start from the bare Wilson vector sin(p_j) and add the range-two
```
B2_j = −(1/3) sin(p_j) Σ_{k≠j} C_k.
```
It gives the correct mixed cubic −1/6 and correct p_j p_k⁴ coefficient +1/72, but gives p_j³ p_k² coefficient +1/36, while exact W4 has −1/720. That independent residual is −7/240 in target minus stencil. The three-axis B3 does not alter it. Therefore add
```
B21_j = (7/120) [sin(2p_j)−2 sin(p_j)] Σ_{k≠j} C_k.
```
It vanishes on every one-axis slice and through degree4; its only degree5 term is −(7/240)Σ_{k≠j} p_j³p_k². Displacements ±2e_j±e_k have ℓ1 range 3 and are distinct from the three-axis orbit. Together sin+B2+B3+B21 match the exact vector through degree5, not the all-momentum symbol. The retained scalar, curved response and W5 normalization are not inferred. If desired, each Fourier displacement can be covariantly lifted by the source's signed shortest-path prescription, for which at flat links and legal AP momenta this exact phase convention is recovered; flat Taylor cancellation is not asserted for noncommuting links.

Replay python3 -B -S packet/check.py. Tests all four components against the pinned exact alias expression, retains signs, and tests the remaining two-axis coefficient after B3 alone.
