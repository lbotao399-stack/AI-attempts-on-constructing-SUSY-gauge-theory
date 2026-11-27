# C15: exact real sign of complete first-lift chi-chi defect curvature

Companion c15_w5_full_chichi_defect.md SHA256
f5768ff6c01e29b3d33866e28da22c26c3c3492fc8fda762e4ae7814b27bed81:
same original pinned Wilson, AP seam, all-shortest path Q, source
normalization and identical noncentral one-link rational defect.
N6^4→N2^4, ratio 3, m=0, no physical Calendar claim.

This certificate encloses the *real* second derivative of the full
charge-normalized same-site retained spin/color trace in
  2526/1000 < h''(0) < 2527/1000.
It does not infer sign from the two finite-field residues.

Use the augmented charged-color operator
  A=[D_W,Q^T; Q,-I].
The lower block of A^-1 is −D_c/3. At the flat point the free AP
Wilson real part is bounded below by δ=1−sqrt(3)/2>1/8, since
the least absolute half-integer time frequency is π/6 and all
spatial Laplacian contributions are nonnegative. The complete
lift T=D_W+Q^TQ has the same lower bound and Q is a co-isometry
at the flat point, including the AP signed wrapping. Factoring
  A^-1 = diag(0,-I)+[I;Q] T^-1 [I,Q^T]
gives ||A^-1|| <= 17. The first and second derivatives of a
changed charged-color transporter are ±4i and −16. The single
forward/backward spin projectors each have operator norm 1.
The changing Q row carries weights 1/(9k(k−1)) on the
eligible offsets, supported in just one cell, so ||Q'||<=4,
||Q''||<=16. Thus ||A'||<=8, ||A''||<=32.

For coarse injection E of four spin basis vectors at site
zero, let v=A^-1 E, u=(A^*)^-1 E, y=A^-1 A'v.
The real wanted trace curvature (both equivalent charged colors;
the neutral color is independent) is exactly
  h''(0) = -6 Re tr[ 2 u^* A' y - u^* A'' v ].
This formula uses the full first-lift Gaussian inverse, not
spectral Gram or a covariance surrogate.

The replay generates candidate u,v,y with small Fourier/
Woodbury solves; their correctness is not assumed. Snap the
three to Gaussian integers divided by 2^48. The checker applies
the independent direct A,A^*,A',A'' stencils as exact integer
pairs with common denominator 108, explicitly including Q
transposition and AP seams. Every candidate entry magnitude,
per real or imaginary component, is <2^48 in its integer
numerator. The maximum absolute direct row sum for these
numerator operators is <20000 even counting both real/
imaginary contributions. Hence all intermediate stencil values
fit signed 64-bit (including residual subtraction); scalar
bilinear products are arbitrary precision Python integers.
Quantization and approximate BLAS cannot certify false
residuals if these exact checks are implemented as given.

The maximum complex-component residual estimates are
  epsilon_v=epsilon_u=31/1266637395197952,
  epsilon_y=35/1266637395197952
on the Mac replay. The last residual uses A' times the rounded
v, not the true v; the following propagation includes the
difference. The number of scalar coordinates per column is
5248 < 73², hence Euclidean residuals ≤73 epsilon. With
d_v=17·73 epsilon_v, d_u likewise and
d_y=17(73 epsilon_y+8 d_v), the exact error per column is
at most d_v,d_u,d_y by the inverse bound and triangle
inequality. Use exact norms ||u||,||v||≤17, ||y||≤17·8·17.
The rational trace error, including factor 6 and four columns,
is bounded by
  24[16(d_u(17·8·17+d_y)+17 d_y)
      +32(d_u(17+d_v)+17 d_v)].
The exact scalar center ± this error lies strictly inside the
stated positive interval. Approximate diagnostics print center
2.526086468096947 and upper radius 5.495e−5; assertions use
rational arithmetic.

Since the gauge-invariant scalar h is even under epsilon
reversal and analytic near zero, h(U_epsilon)>h(U_+) at all
sufficiently small nonzero epsilon. In the actual fixed-V
matched tubes of c15_w5_adjoint_chichi_tubes.md, the native
angle contact is larger on the unperturbed U+ side, whereas
the complete chi-chi mark is now strictly smaller there.
Thus the same-law conditioned Cov(h,contact) is strictly
**negative** on sufficiently small matched tubes. This direction
is opposite to the free single-site Gram component. No claim
on the ambient covariance, separate score cumulant, numerical
tube radius or full normalized response.

Replay: OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -I -B
verify_c15_w5_real_full_chichi_sign.py (NumPy).

