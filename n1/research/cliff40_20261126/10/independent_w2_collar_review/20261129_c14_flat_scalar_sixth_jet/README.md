# W4 flat scalar degree-six jet: unique range-three match is not positive

Scope: original massless z=1 flat W4 quadratic, not integrated C14 body normalization, W5, or curved lift. Source commit 7149adc7a1d6f8c3618a2a1350f8f26f76af1090, blob c045b3de441d0ef35dae4a8c07339cdd7f517cb5, Eq.(4) inverse contact and Eq.(8a)/(13) forward shift. Exact W4 vector jet pinned ../20261129_c14_flat_w4_minimal_range_three/packet/range-two-obstruction.md SHA256 0025895c87606d0668cc1fad721ca25501b98286379cd2f03bf3e78a0e3ebce4; corresponding vector stencil proof ../20261129_c14_flat_w4_minimal_range_three/README.md SHA256 7317ee1590858044d3ca2ed63ff23f7c38b58edd6eace126904ecb9194bede12.

At flat real momentum D=A I+i gamma·B and D^-1+D^-†=I from the native half-contact, hence exact 2A=A²+|B|² with A≥0. Write P=Σ p_i², S4=Σ p_i⁴ and P2=Σ_(i<j) p_i²p_j². B1=p, B3=−pP/6, and B5 as in the pinned prior proof. A2=P/2, A4=−P²/24, A6=p·B5−P³/144. Substituting gives
```
A = P/2 − P²/24 + P (S4−7P2)/720 + O(|p|⁸).
```
Pure sixth coefficient 1/720, pair [p_i⁴p_j²]=−1/120, triple [p_i²p_j²p_k²]=−7/240.

Set C_i=1−cos p_i, S=Σ C_i, E2=Σ_(i<j) C_iC_j, M21=Σ_(i<j) C_iC_j(C_i+C_j), E3=Σ_(i<j<k) C_iC_jC_k. The unique real scalar, invariant under axis reflections/permutations and with translation-invariant ℓ1 range ≤3, matching the full flat scalar jet through degree 6 is
```
A3 = S − E2/3 − (11/90) M21 − (7/30) E3.
```
Uniqueness: even trigonometric polynomials with that displacement range are polynomials in cos p_i of total degree ≤3, by the Chebyshev representation of each frequency. In C variables, substitution into p_i² is a triangular formal change of variables with invertible linear part 1/2. Thus the scalar Taylor jet through degree6 is an injective test; no extra range-three coefficient can remove the defect below. It even applies to every separately reflection-even scalar stencil without permutation symmetry, as the prescribed jet is symmetric. The construction retains the exact scalar axial symbol C_i.

At p_i=π for all coordinates, A3=−96/5. In actual W4 the alias vector is zero under k→−k by absolute convergence, so A=2. The new scalar jet can therefore not coexist with nonnegative scalar across flat momentum using only range three. This is a momentum-space obstruction, even on suitable finite AP tori (temporal period odd for π, spatial periods even for π; alternatively take momenta arbitrarily near that point on larger tori). No claim of failure for every small fixed torus or a specific loose jet error target.

One minimal-range **positivity-only** augmentation is A4=A3+(1/2)S² E2. This is total harmonic range ≤4, vanishes identically on all axial slices and starts in degree8. Since S E2=M21+3E3, the negative cubic correction is at most (11/90)S E2. Hence A4≥S+E2[(1/2)S²−(11/90)S−1/3]. For S≥1 the bracket is positive and increasing. For 0≤S≤1 it is ≥−41/90 and E2≤(3/8)S² (Cauchy on four C_i), so A4≥S[1−(41/90)(3/8)]≥0. This gives a finite real-part-positive flat symbol retaining the scalar low jet and axes. It does not assert the continuum Ginsparg–Wilson circle, bound by 2, absence of curved forces, or numerical usefulness at the edge of the zone.

Replay python3 -B -S packet/verify.py. Exact rational polynomial and UV control; no native numerical trace or external edits.
