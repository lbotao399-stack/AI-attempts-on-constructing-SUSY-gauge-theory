# Exact near-pole cubic parity comparison at finite cutoff

This gives an actual signed-AP lower for a gauge-invariant odd canonical probe at microscopic times, and identifies the scale it does not reach. It does not assume positivity of the fieldwise Pfaffian. It does not identify the canonical mark with the literal separated magnetic Ward row.

Work in the electric representation of the original one-step transfer
\(X=K^{1/2}AK^{1/2}\) on the Gauss-invariant Hilbert space, with \(A=vF\) the Wilson spatial gauge multiplier times the positive native Majorana Fock factor. The trace \(Z=\operatorname{Tr}X^N\) is the original AP signed partition. All Fock operators below act trivially on gauge coordinates. At one spatial site choose one real canonical spin row and three orthonormal colors. With \(c_a\) the corresponding canonical annihilators, set
\[
   \gamma_a=c_a+c_a^\dagger,\qquad W=i\gamma_1\gamma_2\gamma_3.
\]
The CAR imply \(W=W^\dagger\), \(W^2=1\). Under a site gauge transformation the three \(\gamma_a\) transform by a real proper rotation, so their fully antisymmetrized product is invariant. Thus \(W\) preserves Gauss invariance and reverses Fock parity. It commutes with the gauge kinetic factor, first on the ambient cut space and then under the common physical projection. This is an odd local operator in the electric canonical frame. No assertion is made that it is a single literal Berezin insertion in the spatial coherent frame.

The native relative single-CAR estimate from the signed single-slice packet gives
\[
 \|F^{\pm1/2}c_a^{\#}F^{\mp1/2}\|\le C
\]
uniformly in the number of spatial sites, in the spatial gauge field and in the fixed real cap. The proof uses the positive spatial one-body matrix \(b\) in a fixed spectral interval and the uniformly bounded pure-pair matrix in the triangular factorization of \(F\). Consequently \(\|F^{\pm1/2}W F^{\mp1/2}\|\le(2C)^3\). Since \(W\) is unitary and commutes with the scalar \(v\), putting \(M=(2C)^6\ge1\), the original positive transfer satisfies
\[
 M^{-1}X\le WXW\le M X.
\]
In particular the two parity-sector maximal eigenvalues are within a factor \(M\) and the two parity-sector thermal partition functions are within \(M^N\), by unitary identification and the min–max principle. These estimates are for the same original gauge regulator and same signed AP normalization.

There is also an energy-gap lower at a fixed microscopic scale rather than a compactness-only assertion. Write \(X\lvert r\rangle=\lambda_r\lvert r\rangle\), and take \(E=\log(\lambda_r/\lambda_j)\) in the positive probability measure
\[
 d\nu(E)=Z^{-1}\sum_{r,j}\lambda_r^N|W_{jr}|^2
   \delta_{\log(\lambda_r/\lambda_j)}(dE).
\]
Only opposite parity transitions contribute. This is precisely the original thermal pairing of the chosen electric-frame probe; no alternative measure or heat operator appears. The operator-form bounds at \(X\) imply
\(\|X^{1/2}WX^{-1/2}\|,\|X^{-1/2}WX^{1/2}\|\le\sqrt M\), by the bounded extension from the range of \(X^{1/2}\) and by adjointness. Therefore both \(\int e^{\pm E}d\nu\le M\). In particular \(\nu(|E|\le\log(4M))\ge1/2\). For \(0\le u\le N\), the true AP trace obeys
\[
 \frac{\operatorname{Tr}(X^{N-u}W X^u W)}{Z}
   =\int e^{-uE}d\nu(E)
   \ge \tfrac12\exp[-\log(4M)\min(u,N-u)] .
\]
The reflected improvement to \(\min(u,N-u)\) uses cyclicity and self-adjointness of \(W\), not a change of thermal period. Jensen gives the stronger \(M^{-\min(u,N-u)}\) from \(\int E\,d\nu\le\log M\). For a fixed parity restriction on incoming states the same Jensen calculation holds relative to that parity partition, without combining reflected cuts.

This demonstrates uniform nontrivial odd spectral mass in a **fixed fine-lattice** energy window. It does not give mass in \(|E|\le La\) or a nonzero norm after physical time separation \(u\sim s/a\). The relative coherent comparison would have to improve from a fixed \(M\) to \(\log M=O(a)\), or a new estimate would have to confront the current-weighted fine-energy law. The strict-subpole screening of native odd histories and the one-loop-matched diagonal null sequence caution against inferring either improvement from only contact norms. No Ward determinant, X3 closure, or score change.

## Spatially smeared parity probes with no volume loss

The same constants, up to a fixed change, hold with
\(W_f=\sum_x f_x W_x\), where \(f\) is any real deterministic spatial
test normalized by \(\sum_x f_x^2=1\). Indeed distinct single-site odd
unitaries anticommute by the exact CAR, so \(W_f^2=1\).
To bound the relative similarity without summing \(|f_x|\), write
\(F=L L^\dagger\), with the native triangular
\(L=e^R M_b^{1/2}\). By its polar decomposition,
\(F^{1/2}W_fF^{-1/2}\) is unitarily equivalent to
\(L^\dagger W_fL^{-\dagger}\). The latter is the sum of odd
products \(f_xO_x\) of three conjugated native linear CAR rows.
These have bounded coefficients and exponential spatial tails uniformly
in the gauge field: conjugating through the pure-pair exponential
adds a single bounded finite-range row, and powers \(b^{\pm1/2}\)
are exponentially local by analytic approximation on the fixed
positive spectral interval. Truncating the three rows to radius r
changes \(O_x\) in norm by \(C e^{-cr}\) and preserves odd parity.
For disjoint truncated supports the odd anticommutator with the adjoint
row at y is exactly zero. Choosing r proportional to the distance
gives
\[
  \|\{O_x,O_y^\dagger\}\|\le C e^{-c\operatorname{dist}(x,y)}.
\]
Therefore the positive anticommutator bounds the relative similarity
by \(\|\sum f_x O_x\|^2\le C\sum_x|f_x|^2\) by uniform row
summability on the physical spatial lattice. The opposite similarity
follows by adjointness. Gauge invariance and commutation with \(K\)
are unchanged. The microscopic lower thus extends to normalized smooth
spatial smearings, including real Fourier probes, without a factor
of spatial volume. It is still microscopic: summability of these
ultralocal cubic coefficient tails does not pay a positive separated
physical-time limit.
