# Actual three-pivot Wilson chord through a full-dimensional spectator cap

## Physical geometry and observable

Keep the native heavy $N=36,m=-1/2,\beta=4\log36$ AP sources and the frozen aligned direction-one links at clocks 0 and 11. Release clocks 5,6,7 on the same actual original bond. The Wilson terms affected by these links, after dropping exterior constants, are
\[
 E_3(x,y,z)=5x_0+4y_0+5z_0+x\cdot y+y\cdot z.
\]
Both temporal plaquette couplings are present. Conditional on $y$, wings $x,z$ are independent with common tilt $5e_0+y$; the full law is not a product. The original marked cofactor normal form uses all ten endpoints and is therefore $60\times60$ rather than the previous $48\times48$. The no-direct-spectator-source check runs over all three native lags and orientations and includes clock 7. The AP momenta, the two actual source marks, the link rotation convention, the actual smooth signed vacuum and normalization are unchanged.

The computational certificate below concerns the complete true three-coordinate Haar ball $C_r=\{z_0>0,\ |\vec z|\le r\}$ with $r=10^{-11}$. It integrates all $x,y$ exactly by the original two-link polynomial expansion and integrates all $z$ in the cap by uniform interval bounds reflecting the correct conditional tilt, not a fixed axis or independent guess. The cap has positive probability under the full genuine three-pivot law. To see this quantitatively, $\operatorname{Haar}(C_r)\ge2r^3/(3\pi)$ by the quaternion graph Jacobian. The true marginal weight $W(z)=e^{5\beta z_0}Z_{xy}(z)$ varies relative to $W(e_0)$ by at most the bounds $e^{5\beta(z_0-1)\pm\beta|z-e_0|}$. Its global upper is $e^{\beta/10}W(e_0)$ since $5(z_0-1)+|z-e_0|=s-5s^2/2\le1/10$. Thus this is a Haar-positive actual region but occupies only a tiny fraction; there is no claim of control on its complement.

## Exact nested protected contacts with the physical signed ratio

For each signed numerator and vacuum, write $F_j,F_v$ for fine cofactor values and $I_j(z)=E_{xy|z}F_j$, $I_v(z)=E_{xy|z}F_v$. Let $u_j=E_{z|C_r}I_j(z), v=E_{z|C_r}I_v(z)$, and $R=u_j/v$ (never the ratio of local signed estimates). Set $D=F_j-RF_v$ and $D_z=I_j(z)-RI_v(z)$; its full cap expectation is exactly zero. The successive marked scores are
\[
 E_{y,z}=4y_0+5z_0+y\cdot z+r(y)\ell(\beta r(y)),\quad
 E_z=E_{xy|z}E_3,\quad
 \bar E= E_{z|C_r}E_z,
\quad r(y)=|5e_0+y|.
\]
Their actual additive physical contact is
\[
v\,\partial_\beta R
= \mathbb E[D(E_3-E_{y,z})]
 +\mathbb E[D(E_{y,z}-E_z)]
 +\mathbb E[D_z(E_z-\bar E)].
\]
The cap restriction and native cofactor rows are frozen for the Wilson-weight derivative. Each actual scale contribution appears. In particular, averaging the marked force before pairing with the signed contrast would omit a real physical term. On the full three-pivot sphere the alternate first integration of both wings gives exact continued score $4y_0+2r\ell(\beta r)$ and law $e^{4\beta y_0}z(\beta r)^2$, with $z(s)=2I_1(s)/s$. These identities alone do not establish a global sign.

## Certificate inequalities

For each $z$ in the closed cap, the two-link law differs from its true adjacent-link $z=e_0$ baseline by the likelihood tilt $e^{\beta y\cdot(z-e_0)}$ followed by its exact normalization. If $s=|z-e_0|$, its normalized likelihood differs from 1 by at most $e^{2\beta s}-1$. At $r=10^{-11}$, use $s\le2r$ and the sharper $s\le1.001r$ to certify the simple bound $\kappa=60r$. Consequently over the entire cap,
\[
|E_{xy|z}G-E_{xy|e_0}G|\le \kappa\|G\|_{\infty,xy},
\]
where $G(x,y,z)$ retains its actual $z$ dependence in both expectations. All estimates use true cofactor polynomial suprema on the sphere from native interval interpolation, and a corresponding source-dependent error for $(E_{y,z}-5z_0)F_j$ and $(E_3-5z_0)F_j$. The absolute bound on each unshifted/shifted score is finite (the replay uses conservative constants 24 and 22), and the pointwise additional $y\cdot(z-e_0)$ contributes a direct term $\le2r|F_j|$.

Let $E_*$ be the outer anchor at $z=e_0$. Use $e_u=11\kappa+12r$ to bound $|E_z-E_*|$ uniformly. For example, the two-link Wilson baseline energy is in $[-11,11]$, the changed interleaf energy has change $\le2r$, and the standalone $5z_0$ shift is at most $10r$. Thus the outer contact has absolute per-row bound
\[
 B_j=e_u(\sup_z |I_j(z)|+|R|\sup_z |I_v(z)|).
\]
For the middle contact evaluate the raw moment of $E_{y,z}-5z_0$ with any fixed constant removed. If the aggregate contrast is assembled first and only then the conditional mean of this score is subtracted, its representation differs by at most $B_j$ from the exact middle term. For the full true gradient the direct total moment uses $E_3-(11+5z_0)$; it differs from the exact score pairing only by the standalone row pairing $5\mathbb E[D_z(z_0-1)]$, which is bounded by $B_j$ and in fact $O(r^2)$ times the row scales. This direct certificate and the exact split are consistent; one must not add the outer covariance a second time to the direct full score.

## Native outward replay

The native matrix and support check include the actual third pivot with quaternion vector coordinate intervals $[-r,r]^3$, covering the whole ball. The $x,y$ polynomial space remains degree four per wing by the rank-one spin/color-minor argument, giving 1,225 interval solves and three off-grid identity checks. The shifted middle score is enclosed by the separately proved radial 4-ball Taylor method, and the exact total score by its original fine moment expansion; both deterministic weight matrices are contracted into the nodal basis before row interval evaluation. The third cap law is not sampled. Bounds from each fixed $z$ interval are then integrated against the true positive cap marginal. Update with results only after the native replay has finished.

### Antipodal true Wilson orientations and sharper outer covariance

For the negative center cap $C_r^- =\{z_0<0,|\vec z|\le r\}$, conjugation factors in the Majorana readout are unchanged under the link center: evaluate the positive-sheet quaternion $-z$ in the cofactor code. This does **not** preserve the Wilson weight. Conditional on $z=-e_0$, the true adjacent two-link action is $5x_0+3y_0+x\cdot y$ (plus the fixed constant $-5$), and $E_{y,z}-5z_0=3y_0+r(y)\ell(\beta r(y))$. The lower-degree spectator cofactor tests remain unchanged, but the native angular integration must use unequal axial tilts $5\beta$ and $3\beta$ and its nonsymmetric moment matrix. The two caps therefore compare different actual conditional Wilson laws. Neither is used as a replacement for the full third Haar sphere.

The pure Wilson continued score is better than the generic first-order likelihood bound at these anchor points. For $\sigma\in\{-1,+1\}$ and any $z\in C_r^\sigma$, axial center law at $\sigma e_0$ preserves rotations of all three-vector coordinates of $x,y$. For scalar $E_{xy,\sigma}$ and the partition, the tilt $e^{\beta\vec y\cdot\vec z}$ can therefore be replaced exactly by $\cosh(\beta\vec y\cdot\vec z)$. Also $|z_0-\sigma|\le r^2$. Since $\cosh u\le e^{u^2/2}$ and $\beta<15$, the normalized even tilt perturbs the expectation of the scalar baseline $|E_{xy,\sigma}|\le11$ by $O(r^2)$ with an explicit coefficient below $4000$ for $r\le10^{-8}$. The mean new transverse term is itself quadratic: its numerator has $(\vec y\cdot\vec z)\sinh(\beta\vec y\cdot\vec z)$, bounded by $\beta r^2 e^{\beta r}$. The longitudinal including standalone $5z_0$ part changes by at most $6r^2$. Thus $|E_z-E_{\sigma e_0}|\le10000 r^2$ in either cap, and the exact outer contact is bounded by this quantity times $(\sup|I_j(z)|+|R|\sup|I_v(z)|)$. This uses scalar Wilson symmetry, not any claimed symmetry of the signed cofactor itself.

The probability ratio of the two very small caps is itself highly unequal. Using the same even-tilt argument, their ratio is $e^{-10\beta} Z_-/Z_+$ up to a relative $O(\beta^2r^2)$ factor, where $Z_\sigma$ integrates $e^{\beta(5x_0+(4+\sigma)y_0+x\cdot y)}$ on the full two-link sphere. In particular it is at most about $e^{-8\beta}$ since $Z_-/Z_+=E_+[e^{-2\beta y_0}]\le e^{2\beta}$. This prevents overinterpreting agreement of signs at antipodal caps as an unrestricted average.

### Certified comparison at both cap orientations

`check_n36_true_third_pivot_cap_plus.mjs` and `check_n36_true_third_pivot_cap_minus.mjs` ran successfully. Each uses 1,225 directed interval native 60-dimensional cofactor solves and three off-grid checks, integrating all $x,y$ and covering the full-dimensional closed $z$ cap $|\vec z|\le10^{-11}$ on its indicated sheet. Independent `check_third_pivot_original_source_support.mjs` passed 432 temporal/orientation checks. The actual signed vacuum on the positive cap is in $[0.9782833484,0.9782833892]$, and on the negative cap in $[0.9739841547,0.9739841956]$. The normalized frozen Wilson-score responses are:

| protected score response | positive center cap | negative center cap |
|---|---:|---:|
| full $\partial_\beta(P/I_v^2)$ | $[2.8366,2.9901]×10^{-32}$ | $[3.6020,3.7561]×10^{-32}$ |
| full $\partial_\beta(\widehat\delta/I_v^2)$ | $[-2.2701,-2.2127]×10^{-32}$ | $[-2.8731,-2.8154]×10^{-32}$ |
| middle contribution to $\partial_\beta(P/I_v^2)$ | $[1.458,1.625]×10^{-32}$ | $[2.218,2.385]×10^{-32}$ |
| middle contribution to $\partial_\beta(\widehat\delta/I_v^2)$ | $[-1.258,-1.193]×10^{-32}$ | $[-1.856,-1.791]×10^{-32}$ |

The per-component physical outer-z term is explicitly retained as an interval, at most $3.453×10^{-32}$ for an unnormalized row and $5.0×10^{-45}$ for either normalized Ward product under the quadratic bound. The exact integer checker `check_exact_native_third_cap_sign_separation.mjs` passes 54 checks: all six actual row signs hold for both within and middle responses on both caps, both complete normalized product signs agree, and negative-cap absolute middle and complete responses exceed the positive-cap upper bounds by more than 20%. The centers' distinct normalized Wilson $(x,y)$ partitions are approximately $1.0380849624×10^{-6}$ (relative to $e^{11\beta}$) and $1.9467259632×10^{-6}$ (relative to $e^{9\beta}$), so the ratio of cap masses is near $(1.8753)36^{-48}$, not near one. The complement of both caps dominates the unrestricted third sphere, so this is not an ambient sign conclusion.

Independent review confirmed the actual distinct Wilson tilts, separate marked between/outer corrections, and no inference from caps to the unrestricted sphere.