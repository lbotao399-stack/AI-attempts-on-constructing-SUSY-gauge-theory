# Independent review of the centered gluino spectral tail

I checked the [mesoscopic spectrum theorem](mesoscopic_gluino_spectrum.md), Git blob `9ce031a5af9b053d1c4de42bf4c3ec354421f937`, SHA-256 `22051e8a4ff1077f1687776f03d48b0d879c30dbf3d19062a662cd28a3cf75e6`, with input main `6cbc514fe0fb456001149c5a37d7fe3a40fe4b30`.

**Two endpoint rows.** In each side-$b$ cell the [literal root path](uv20_exact_blocking.md) first follows the ternary digits shared by its side-$L$ subcell, then the digits within that subcell. Thus the site gauge change along the full root paths takes all the interior parallel transports in $Q_L$ to identity up to one unitary per coarse row. The seam remains the antiperiodic spin seam. The transformed adjoint links differ from identity at an internal edge by the chord of its actual rooted carry loop. The [mean carry estimate](carry_loop_filling.md) bounds the sum of their squared chords per fine site by $C(b^{-1}+\beta^{-1/4})$ in vacuum expectation, including the $4V/b$ exterior edges. This estimate is established at the level of individual link differences, before the passage from the Laplacian to $D^*D$. The Wilson stencil turns it into a normalized squared Hilbert–Schmidt bound on the Hermitian Wilson difference. In the two spectral bases a sign difference between opposite bands costs at most $\sqrt2$ times the eigenvalue difference by the common gap, and equal signs cost zero. The half-overlap normalization gives (3) of the reviewed manuscript. Multiplication by the charge matrix or the remaining row unitaries preserves singular values.

**Comparison at zero fine mass.** Write $D_m=m+(1-m)D$, $m=L^{-4}$. The resolvent identity for $(1-D)D_m^{-1}$ between the two fields has exactly two massive inverses and one difference of fine overlap matrices. The two compressions are contractions. The squared norm after division by $L$ and by the square root of the coarse dimension therefore costs at most
$$
 L^{-2}\frac{12V}{12M^4}m^{-4}C(b^{-1}+\beta^{-1/4})
 = CL^{18}(b^{-1}+\beta^{-1/4})\le C'L^{-14}.
$$
Here $M=N/L$, $L^{128}\le\beta$ and $b$ grows faster than every fixed power of $L$. Truncating this matrix at singular value $1/L$ leaves an operator of norm at most $1/L$ and removes expected rank fraction at most $C L^{-12}$. At a positive fine singular value $|z|>L^{-2}$ of the normal overlap the mass-removal difference is $m(1-z)^2/[z(m+(1-m)z)]$, of magnitude at most $m/|z|^2\le1$. Thus after scaling and compression the operator cost is $1/L$ on each field. Each omitted fine band, irrespective of its inverse size, costs at most its full rank. The [summed fine count](plaquette_low_mode_count.md) gives mean coarse rank fraction $CL^4(L^{-8}+N^{-4}+\beta^{-1})\le CL^{-4}$. In the original vacuum a fine zero has zero measure. Consequently the remaining difference between the two centered, compressed matrices has norm at most $3/L$ after an expected rank loss of fraction $CL^{-4}$. Singular-value interlacing gives the claimed comparison of tail counts with thresholds shifted by $3/L$. This use of rank requires no bound on the inverse inside the removed band.

**Free normalization.** For coarse momentum $p$ on the antiperiodic thermal grid let $q=p+2\pi n$ run over aliases with $q/L$ in the principal fine cube. Applying the normalized flat cell average $Q_L$ to a normalized fine plane wave and expressing the output in the normalized coarse plane wave gives amplitude $\prod_{\mu} L^{-1}\sum_{s=0}^{L-1} e^{i q_\mu s/L}$. Its absolute square is the weight in the manuscript. Orthogonality of the fine plane waves and coisometry give sum one over all aliases. The four spin and three adjoint color coordinates give twelve singular values per coarse momentum; the normalized count divides by that same multiplicity.

For $k=q/L$, set $a=-1+\sum_\mu(1-\cos k_\mu)$ and $\omega=(a^2+|\sin k|^2)^{1/2}$. Inverting the half-normalized symbol gives $D(1;k)^{-1}-1=-i\gamma\cdot\sin k/(\omega+a)$. At small nonzero $k$, $\omega+a=|k|^2/2+O(|k|^4)$ and $\sin k=k+O(|k|^3)$, so the difference from $-2i\gamma\cdot k/|k|^2$ is bounded by $C|k|$. The origin is its only pole. Every nonprincipal alias consequently costs at most $C$ in scaled operator norm since $|q|\ge\pi$. At the principal alias the two endpoint weight differs from one by at most $C|p|^2$ near zero, uniformly in $L$. Thus each free singular value is within $C$ of $2/|p|$ on the whole cube excluding zero. The thermal grid avoids zero exactly.

For completeness, at every fixed nonzero $p$ the limiting free singular value equals
$$
 2\left|\sum_{\substack{n\in\mathbb Z^4\\\mathrm{aliases}}}
 \left(\prod_{\mu\ {\rm axes}}
 \left[\frac{\sin((p_\mu+2\pi n_\mu)/2)}{(p_\mu+2\pi n_\mu)/2}\right]^2\right)
 \frac{p+2\pi n}{|p+2\pi n|^2}\right|.
$$
Factors at zero take their continuous value one. Indeed truncating to $\max_\mu|n_\mu|\le J$ gives an error at most $C/J$ uniformly in $L$ because the fine scaled norm is at most $C/|q|$ and the weights sum to one. The same bound holds for the limiting weights by Fatou. The remaining finite sum converges uniformly on compact sets away from zero, and the Clifford identity makes each singular value twice the norm of the displayed real vector sum.

**Growing tail and fourth moment.** For $t$ sufficiently large the free count is bracketed by the shifted-grid fractions in the two balls of radii $2/(t+C)$ and $2/(t-C)$. A grid cube has circumradius $2\pi/M$, and a ball of radius $s$ has normalized four-volume $s^4/(32\pi^2)$. Counting by inclusion of cubes gives an error bounded by $C(M^{-1}t^{-3}+M^{-4})$, including any boundary ties. The change from the two $t\pm C$ denominators is at most $C t^{-5}$. Adding the rank comparison, including the lesser shifts $3/L$, gives
$$
 \mathbb E_{\rm vac}\left|t^4 n_L(t)-\frac1{2\pi^2}\right|
 \le C\left[t^{-1}+t/M+(t/M)^4+(t/L)^4\right]
$$
for large fixed lower threshold and $t\le L$. Hence (1) holds for every stated sequence. For (2) integrate the corresponding unscaled bound against $4t^3\,dt$ through $L$. The fixed initial interval costs a constant. The four errors above this interval cost at most $C[1+L/M+(L/M)^4]$, using the integration of $CL^{-4}$ over the weighted interval. The leading term contributes $(2/\pi^2)\log L$ up to a bounded constant. Taking the absolute value before the vacuum average is valid by the integrated absolute-error bound. Modes above $L$ remain unconstrained in the untruncated fourth moment.

I accept (1) and (2) for the original vacuum and the stated shrinking physical resolution.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
