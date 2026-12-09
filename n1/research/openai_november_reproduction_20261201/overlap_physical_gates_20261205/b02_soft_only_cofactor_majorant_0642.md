# UV-free soft pressure target for the native massless B02 comparison

Pin: main ce301a0aa5a4d3428e4f948e7f7bd04e8845f23d. The target is exactly the original massless AP adjoint overlap regulator and physical reflected source. This only replaces an auxiliary majorant for the raw source; it does not deform the target observable, change the tuned trajectory, or cut out Pfaffian-zero fields.

## The smallest singular-valuewise floor, without a bulk mass deformation

Write \(s_1\le\cdots\le s_d\le1\) for singular values of \(D\) on an admitted gauge field, \(p_0=\prod_i s_i^{1/2}\) for the original nonnegative Pfaffian, and define the nonnegative auxiliary weight
\[
B_m(U)=\prod_{i=1}^d \max(s_i(U),m)^{1/2},\qquad 0<m\le1.
\]
This is a spectral majorant, not a new proposed physical action. It acts only below \(m\), \(p_0\le B_m\le1\), is exactly gauge and AP-translation invariant, and remains positive at any nullity. With \(k\) ordered source rows in a fixed spin-color/cell Hilbert norm, the unitary-congruence/complementary-Pfaffian estimate gives
\[
|I_k(D;F)|\le \sqrt{\det(FF^*)}\prod_{i>k} s_i^{1/2}
      \le\sqrt{\det(FF^*)}\,m^{-k/2}B_m(U).
\]
Here the first product uses actual singular values of the full skew form, because the charge matrix is unitary; redundant rows follow by continuity or vanish. No vacuum division is used. The second estimate is sharp as a singular-valuewise majorant: for \(s_k\le m\le s_{k+1}\), \(m^{-k/2}B_m=\prod_{i>k}s_i^{1/2}\) exactly. If both boundary values are zero the equality holds as \(m\downarrow0\). This sharpness does not permit choosing a configuration-dependent floor and then pretending its auxiliary measure has the fixed-\(m\) estimates.

## Consequence in the genuine physical product Gram

Use the finite reflected source and fixed microscopic spectator dictionary from the B02 product comparison: one centered chiral insertion at physical row scale \(t\), its opposite-chirality reflection, and bounded Wilson spectators whose reflected mismatch is pointwise bounded by a fixed finite sum of original strip plaquette energies. The actual raw chiral density \(R_F(0)\ge0\) contains only \(k=0,2,4\) row terms. Taking absolute bounds gives
\[
R_F(0)\le C t^2(1+m^{-2})B_m,
\]
even on source-saturated vacuum-zero configurations. Nothing is replaced on the left.

Let \(Z_B=\int B_m\,d\mu_\beta\). The same \(\beta/2\) energy argument as for the native massive comparison applies to the *auxiliary* normalized positive weight \(B_m/Z_B\): \(B_m\le1\), \(Z_B\ge Z_0\), and the original global vacuum lower and gauge upper estimates are enough for its total energy tail. Exact lattice translation invariance then implies its expected energy for each fixed plaquette is \(\le C/\beta\), with orientations kept distinct. This proves the massless physical Gram estimate
\[
G_0\ \ge\
  -\,C\,\frac{t^2(1+m^{-2})}{\beta}\frac{Z_B}{Z_0}\,I
\]
for that fixed dictionary, with its original \(Z_0\) intact. In contrast to the globally physical positive-mass majorant, no high singular value changes at all in \(B_m\); the deterministic UV factor \(\exp(cVm^2)\) is not built into this comparison. On \(t\asymp N^{-1}\), a sufficient condition for this slice is \(Z_B/Z_0=o(\beta)\) at a fixed \(m=c/N\), \(c>0\). This is not a conclusion about every B02 source or its continuum convergence.

## The actual pressure quantity, including sectors invisible to the vacuum law

Where \(p_0>0\), with \(n_U(v)=\#\{i:0<s_i<v\}\),
\[
\frac{B_m(U)}{p_0(U)}
 =\exp\!\left(\tfrac12\int_0^m n_U(v)\,\frac{dv}{v}\right).
\]
On a field with nullity \(q>0\) the same formula instead multiplies \(m^{q/2}p_{\rm red}(U)\), with \(n_U\) counting only nonzero singular values. Consequently a sufficient proof of the pressure condition must bound the actual vacuum exponential moment on \(p_0>0\) **plus** the separate positive reduced-Pfaffian contributions from every admitted null sector. A first moment of the density of states alone cannot bound the exponential moment or capture the omitted sectors. If one had an appropriate native pressure estimate this would transfer the original signed mismatch without paying a UV-extensive normalization; it is not obtained from the existing massive energy estimate.

Check: the finite floor inequality is just a product of two monotone sets of actual singular values. Threshold equality tested separately at repeated and zero singular values. This result changes no gate or rubric.


## Stronger envelope: cap only two Takagi pairs

The independent B02 lane sharpened the cone exactly. A complex skew form has paired Takagi singular values \(s_{2i-1}=s_{2i}=a_i\). For \(r=2\) one can take just
\[
B_{r,m}=\prod_{i\le r}\max(a_i,m)\prod_{i>r}a_i
\]
throughout the previous proof. In fact \(m^j\prod_{i>j}a_i\le B_{r,m}\) for every \(0\le j\le r\), so this majorizes the full \(0,2,4\)-row source and is no larger than \(B_m\). If more than \(r\) pairs vanish, the source and the new majorant both vanish by saturation. Thus only sectors that the actual source can saturate are relevant to this transfer. The true plaquette expectation proof still applies because \(p_0\le B_{r,m}\le1\) and the cap is translation invariant.

For an explicit pressure criterion set
\[
\Gamma_j=Z_0^{-1}\int\prod_{i>j}a_i\,d\mu_\beta,\qquad
1\le\frac{Z_{r,m}}{Z_0}\le 1+\sum_{j=1}^r m^j \Gamma_j .
\]
For each field \(B_{r,m}\) is exactly one of the terms in the sum including \(j=0\), according to how many of the first \(r\) pairs lie below \(m\); this proves the upper bound. A native \(\Gamma_j=O(N^j)\) would suffice at \(m\asymp1/N\) without any uniform inverse bound or globally massive partition ratio. Another exact diagnostic is \(d\log Z_{r,m}/d\log m=\mathbb E_{r,m}\#\{i\le r:a_i<m\}\) for almost every \(m>0\), by differentiation under the fixed-volume integral. Neither sufficient estimate is yet proved in the original law.
