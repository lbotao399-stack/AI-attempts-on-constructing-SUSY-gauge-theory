# Exact analytic second Fréchet derivative and cubic geodesic response

Actual finite (4^3\times6) seed944872 path, same flat toron, site scramble, source profiles and field ordering as FRECHET_GEODESIC_944872.md. No gauge-average or coupling extrapolation. Second derivative is analytically calculated; no fitted slopes. All numerical arithmetic floating, not interval-certified.

Let H(s) be the native hermitian Wilson kernel; write H_j=H^(j)(0), K_j=K^(j)(0) for the sign-positive projector. Exact derivative of microscopic link (U_2=-\theta^2 U_0) and
[
(r_2)_{ab}=\tfrac12\mathrm{tr}\{\sigma_a[U_2\sigma_b U_0^\dagger+2U_1\sigma_b U_1^\dagger+U_0\sigma_b U_2^\dagger]\}.
]
Fourier transform this native, real adjoint derivative by the same forward/backward symbol formula as H_1. Flat momentum-charge blocks have explicit ±ω spectrum. For each 4x4 spin block choose unitary bases for ± eigspaces (numerical diagonalization only within 4×4); 2304 plus and 2304 minus states. Denote H_1 in that basis `A_{++},A_{+-},A_{--}`, H_2^{+-} the second variation mixed block. Let (B=(K_1)_{+-}=A_{+-}/(\omega_++\omega_-)), entrywise denominator; (K_1) has zero diagonal blocks.

Differentiate (K^2=K) twice: (K_0K_2+K_2K_0+2K_1^2=K_2). Thus
[
(K_2)_{++}=-2BB^\dagger,\qquad (K_2)_{--}=+2B^\dagger B.
]
Second derivative of ([H,K]=0) gives ([H_0,K_2]=[K_0,H_2]+2[K_1,H_1]). In mixed corner,
[
(K_2)_{+-}=L=\frac{H_2^{+-}+2(BA_{--}-A_{++}B)}{\omega_++\omega_-},\qquad (K_2)_{-+}=L^\dagger.
]
This determines every block, since spectrum separated. Dense matrices are at most 2304² complex, no dense eigensolve. Diagonal blocks are applied as nested B actions without materializing them. Independent check: mixed equation for every entry, diagonal commutators for a random vector each. Hermitian positive/negative diagonal of H1 checked.

Native D=ΓK+(1−Γ)/2, centered P=−(D⁻¹−1)Ci; differentiate inverse twice:
[
P_2=D_0^{-1}\Gamma(K_2-2K_1D_0^{-1}\Gamma K_1)D_0^{-1}Ci.
]
The exact first derivative obtained in this eigenbasis agrees with the previous independently assembled projector symbol action to max4.79e−18. Return P1,P2 to native AP Fourier space, exact common site scramble; preserve all source columns locally and compact ten cross and twelve local source blocks.

## Analytic coefficient and parity

Connected protected Fierz discrepancy (F_c=8\sum w^2), local singleton (F_l=\sum m_x m_y). Since w0=m0=0, expand (w(s)=s w_1+s^2w_2/2+O(s^3)) and same for m. The Taylor coefficients are exactly
[
c_2=8\sum w_1^2,\quad c_3=8\sum w_1w_2,
\qquad
\ell_2=\sum m_{x1}m_{y1},\quad
\ell_3=\tfrac12\sum(m_{x2}m_{y1}+m_{x1}m_{y2}).
]
Ten profiles: (c_2=1.38943457459655\cdot10^{-10}), (c_3=-1.40021100482702\cdot10^{-11}), (ell_2=1.2472015120866\cdot10^{-12}), (ell_3=-1.55938405368318\cdot10^{-12}). Full coefficients (1.40190658971742\cdot10^{-10}) and (-1.55614941019534\cdot10^{-11}). Thus the native response is neither even nor odd in this **actual chosen** link displacement s, by explicit nonzero Taylor coefficients of both parities. This is not the simultaneous sign reversal of coupling and gauge field and does not violate any symmetry. It has an ordinary cubic contribution. The geodesic is gapped and smooth on a neighborhood of zero (strict collar support and invertibility at zero).

For s=.25,.50,.75,1, actual relative vector error from first derivative only: (.038719,.077315,.115783,.154062). Including exact second derivative predicts (w(s)/s\approx w_1+s w_2/2), errors (.002437,.009385,.020293,.034615). Cubic model for connected F/s² (actual in parentheses): (1.3544293 (1.3527047), 1.3194240 (1.3133458), 1.2844187 (1.2725917), 1.2494135 (1.2316097))e−10. Dividing residual by s² yields a smooth fourth-order-scale estimate (−2.7594,−2.4313,−2.1026,−1.7804)e−12; not a fourth-order derivative. Full model similarly improves. No fit needed.

The actual tangent has nonzero microscopic curvature: differentiating each 4-link plaquette at s=0 gives max norm .00222619917, RMS .00049112314 and all 2304 nonzero above1e−12. Link angle RMS .03667784576, max .05405661569. Ordinary pure flat-family tangent (change commuting toron holonomies or smoothly gauge-transform flat field) has w=m=0 identically; their first variations vanish. Thus the first derivative here is sensitive to nonflat deformation, not merely the large total link angle. This does not isolate a unique field-strength term at second order; interference with flat toron motion is possible.

## Independent validation and artifacts

H2 sparse central FD at ε=.002 max error1.35e−10 (only cross-check; formula exact), Fourier H2 action vs native independent sparse derivative relative2.28e−15, H1 diagonal Hermiticity5.55e−17, mixed commutator5.08e−18, diagonal random commutator1.05e−16. First source replay4.79e−18. Elapsed18.60s two threads. Independent compact mixed Wick contraction uses unrestricted 12-index spin/color bilinear K with symmetric polarization in first/second P, rather than w projection; all c2,c3,l2,l3 per-profile errors ≤8.73e−21,5.44e−22,2.69e−23,5.13e−24 respectively, confirms full cubic sign and factor. NPZ ZIP CRC/no pickle checked.

- `second_frechet_944872.py` SHA1998effb799d2ab5df1ed2f9aae186e7da011f3d7e2b5a3016c72e4fd2c2ef0b
- raw per-profile `second_frechet_944872.jsonl` SHA78ac2ee7b6c8a7c4ebad4ae6c05b2d928572c9d94cce20fc17835aa6c4947940
- compact84KB `second_frechet_944872_compact.npz` SHA56efcd3b013f25a7628d71b57f1827d4bfabd44caac7a37a88f032ba5fecf3fa
- raw9MB local `second_frechet_944872_raw.npz` SHA609ace2dbb25df3aa0ce5452a41dcbbc3afe511fcf0ab2de4f08945433ab0e89
- independent `audit_second_frechet_944872.py` SHAceac834d37b76d86b30632b37da8853894791c81453f10f187fda1a6a5119df1; audit JSON SHAe07264e7efea0faabde9de40deb12b52bbdc5f2075e506d5dfffce94dcca6f95.

Full derivative replay uses original initial/accepted endpoints and first derivative NPZ, itself reconstructible in ~8s. Compact arrays suffice for independent c2,c3 and local singleton Wick replay. This is not a claim about actual normalized current coefficient, beyond-all-orders term, equilibrium, gauge average, continuum, or grade.
