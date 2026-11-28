# All harmonics of one native 88-coefficient parity block

This certificate uses no new marked solves, GPU, queue, or Git. It reads the hash-pinned native 88-coefficient measurements/held-outs and exact stored 44×44 inverse residual from ALLW-BLOCK11.md. Original law: N6 beta8, m=−1/5184, AP odd screw, four actual q,s,r,w raw links, with the r32 mark already integrated. The sign below refers to the completed c-odd axis-odd block only at the matching frozen exterior. Other 622 coefficients and the total thermal sign remain open.

## Exact physical scalar contraction

At w=(z,te1) and original relative azimuth q_perp·s_perp=c, (q_perp×s_perp)_1=d, the true share-face argument is u=z(xy+ab+c)+t(ay−xb−d). The n-th character is U_n(u) with true Wilson expansion coefficient (n+1)I_{n+1}(8)/4. No phase-frozen coefficients or positive-kernel approximation. For each block monomial x^i a^j y^k b^l c d^m z^u t (u=1,3), expand the power of the original six terms xy,ab,ay,−xb,c,−d. Transverse azimuth moments kill terms unless the final powers of c,d are even. Longitudinal axis moments kill unless the final powers of a,b are even. These conditions together with j+l+m odd force the remaining power of t even, so w integration uses exact polynomial moments z^k(1−z²)^h. n=0,1 vanish exactly.

For even azimuth exponents (2v,2w), use E cos^{2v}(phi) sin^{2w}(phi)=(2v)!(2w)!/[4^{v+w}v!w!(v+w)!]. Conditional single axis a on the spatial S² radius given x gives the explicit moment E[a^{2p}(1−x²−a²)^h|x]=(1−x²)^{h+p} Σ_j (−1)^j choose(h,j)/(2p+2j+1). All q,s,w radial moments use original native e^{24x},e^{40y},e^{40z} tilted S³ coordinate Haar. Each uses an outward Taylor tail and interval ratio with its true normalizer. Numerical output is integer directed 160-bit fixed point; no floating quadrature of the angular integral.

## Direct error transport and physical same-law denominator

After summing the finite character weight vectors J over the desired modes, compose J with the exact stored dyadic Vandermonde inverse *before* multiplying by directed physical node intervals. This preserves correlated linear error and avoids an arbitrary maximum width times 88. The small Neumann residual is separately bounded using exact inverse residual and each functional norm. The direct total intersects the independent sum of per-mode intervals; directed n2 intersects the older isolated invariant contraction. The uniform physical N20 tail comes from the original SU2 harmonic overlap and the exact block coefficient envelope, not fitted coefficients.

n3..20 directed raw positive interval [1.6730959661,1.9530326776]e−9. Whole one-block all harmonics incl tail [1.7379529828,2.0274457866]e−9; all n2..20 individually positive. Native uncertainty radius <1.447464e−10, Neumann repair <4.582e−20, uniform tail <5.192e−17.

For this same frozen exterior, the full q,s,w **unmarked bare** heat average is computed independently via scalar SU2 radial Fourier ratios for all three integrated links (with r32 normalized). It is 1338.8107134942854 displayed. The already certified genuine full-four Pf/reference cap gives D_fibre<1658.539, with true D_fibre>0 by native positive orientation. Thus the completed block contributes strictly >1.0478820e−12 to the same-law normalized fibre marker, not to the combined G4 or the whole signed thermal Z. The simultaneous unresolved blocks may overwhelm this.

## Replay
```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B -W error allw-block11-integrate.py
```
Expected matching JSON allw-block11-integrate.json. The replay checks all data/interpolation material and physical Pf-cap digests.
