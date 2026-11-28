# Genuine 710 tensor block (c-odd, axis-odd) completed

Pinned native scenario: N6, beta8, m=−1/5184, AP odd screw, original q/s/r/w and same true signed physical normalization used by MIDDLE and ALLW. This is exactly one of the four parity blocks. It does not claim a full 710-coefficient fit, a full all-w marked sum, or the full G4/thermal sign.

## Directed native rows

The four physical branch parities are built from c→−c and the proper axis mirror (a,b,d)→(−a,−b,−d), then original post-r raw marked values are extracted as (p_{++}−p_{+−}−p_{−+}+p_{−−})/(4|c|). This is the c-odd axis-odd projected coefficient at the actual w angle, **not** a positive-kernel approximation; the real original shared Wilson coupling is integrated afterward. Both old and new measurements use the same signed 48-port residual certificate, original positive full-four Pf orientation, true original degree5 r polar Haar moments and icosahedral angular cubature. Every geometry input is exact dyadic rational plus enclosed square roots. Training includes 44 fixed rational q,s positions from the exact condition matrix, and w=(3/5,4/5) or (5/13,12/13). Eight truly measured prior bank rows are replayed, and 288 new training branch enclosures are directly evaluated.

The eight validation q,s positions are chosen by declared first-available rule from the original MIDDLE dyadic grid, all disjoint from the 44 fitted positions. Two genuine held-out w positions are (7/25,24/25) and (−8/17,15/17), both outside angular training. There are 64 new held-out branch enclosures. All 16 held-out projected intervals are nonzero and intersect the independent predicted interval after directed error propagation.

## Transfer and propagated error

The two mature physical angular weights are zt and z³t. The exact 2×2 angular inverse is applied before the 44×44 rational spatial Vandermonde. The computed floating inverse is then treated as *exact stored dyadics*; exact integer contraction verifies ∥I−RV∥∞. Combine directed raw measurements with the observed inverse residual via Neumann bound. This yields all 88 output coefficient intervals and maximum coefficient radius <4.600616e−9. Held-out predictions use the direct functional vector v^T R and an explicit propagated residual remainder (not multiplying a worst radius by all coefficients); held-out midpoint mismatch <1.168e−18 and largest summed outward error radius <4.744891e−12. These are absolute raw normalized-tilt quantities with common exterior factors excluded, not an unweighted regression.

## Exact original harmonic foothold, not integrated sign

For w=(z,te1), u=q·(ws)=z(xy+ab+c)+t(ay−xb−d). A c-odd/axis-odd polynomial uniquely eliminates n=0,1 contributions using the actual relative azimuth and axis reversal symmetry. In U2(u)=4u²−1, only 8zt·c·(ay−xb−d) can survive with this block. Original n2 Bessel coefficient yields 6·I3(8) times exact c²d moments and w z-angle moments. The directed physical n2 contribution is in [1.6144144e−11,1.2312599e−10], strictly positive for *this block and this harmonic*. All q,s,w bare independent tilt normalizations remain original (24,40,40); r32 already integrated. The coefficient-weight sum for separated c,d factors is <2.629830e−7. Uniform Bessel-overlap tail above N20 for this block is <5.19133e−17, for full or restricted angular sectors, because replacing s by a unit quaternion rotation preserves each unitary harmonic norm. The uncontracted n3..20 terms and 622 other coefficients may change total sign. No claim is made about those.

## Replay

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B -W error allw-block11.py ../e07_screw_lowN_true_shared_face/native.py ../legacy >allw-block11.jsonl
python -B -W error allw-block11-join.py >allw-block11-result.json
```
Sibling files and local earlier proof artifacts are pinned; strict short solve replay uses saved current JSONL. No Git or GPU used.
