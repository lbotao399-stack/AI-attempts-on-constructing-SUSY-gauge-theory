# Exact October blocking of a quantized Wilson flux

Issue 85, fundamental $SU(2)$, project input `631d2c14e08846b3c3264005c11ed463d05e5c73`. Li Botao, human operator. Calculation by OpenAI Codex. Use the original Pauli normalization: the positive $12$-plaquette has matrix $g=\exp(if\sigma_3/2)$, where $f=4\pi/(Ln)^2$, $Ln$ is the fine side, $n$ the coarse side, and $L$ the odd blocking ratio. All other plaquette planes have zero flux. On the universal cover take $U_1(x)=g^{-x_2}$ and the other positive links equal to the identity. In periodic gauge the second link on the last $x_2$ slice is $g^{Ln x_1}$ and the first link uses $x_2\bmod Ln$. The gauge transformation between these representatives is $g^{-Ln x_1\lfloor x_2/(Ln)\rfloor}$; $g^{(Ln)^2}=1$ makes the double seam consistent. [Flux and seam convention](../gauge_running/constant_flux_obstruction.md) · [Actual October frames and connectors](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L52)

Fix $J$ and the original positive frame and predictor cutoffs. For all sufficiently large $n$, uniformly over odd $L\ge3$, the site and bond predictions are deterministic. Their $12$-plaquette is **exactly** $g^{L^2}$, at every coarse site, including the seam.

First, the [internal rectangle estimate](connector_frame_curvature.md) bounds every path loop in the minimizing-frame test by $9(d-1)^2 |f|/2$, where $d-1=(2J+6)L$. This bound tends to zero as $n$ grows, uniformly in $L$. Thus the actual minimizing frame is selected. On the cover let $h_c(u)$ be the centered frame at offset $u$ on the patch with coarse site $c$. Translation from the origin to $Lc$ is the local gauge transformation $g^{Lc_2 u_1}$. At the origin constant Cartan conjugation fixes the fine input and the frame at its center, so uniqueness fixes $h_0(u)$ under that conjugation. All $h_0(u)$ consequently lie in the same maximal torus. The October endpoint covariance gives
$$
 h_c(u)=h_0(u)g^{-Lc_2u_1},\qquad
 Q_{c,1}(u)=g^{-L^2c_2-Lu_2},\qquad Q_{c,2}(u)=g^{Lu_1},
 \qquad Q_{c,3}(u)=Q_{c,4}(u)=1.
$$
Here $Q_{c,i}$ is the actual connector before selecting the bond predictor. The cancellation uses both independently centered endpoint frames even when their patches overlap. It is valid on the periodic field by patch gauge covariance. [Frozen frame transformation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Predict.lean#L148-L160)

Each offset coordinate is the sum of $J$ independent uniforms on the $L$ centered integers. Averaging $g^{Lu_i}$ gives the real scalar
$$
 \left(\frac{\sin(L^2 f/4)}{L\sin(Lf/4)}\right)^J .
$$
Its difference from one is bounded above in absolute value by $J L^2(L^2-1)f^2/96\le J\pi^2/(6n^4)$, using $1-\cos a\le a^2/2$ and the single-roll variance $(L^2-1)/12$. Eventually the scalar is positive and the minimum bond cost, one minus the scalar, is strictly below the predictor cutoff. The normalized quaternion means thus give $P_1(c)=g^{-L^2c_2}$ and $P_2(c)=P_3(c)=P_4(c)=1$ in cover gauge. The coarse periodic seam on the second links is $g^{L^2n c_1}$. The other plaquettes are identity. [Roll law in Lean](OctoberRollCharacter.lean) · [Source and compiled-object receipt](october_roll_character_replay.json)

For $F$ the sum of positive Wilson plaquette prices, this gives the exact ratio
$$
 \frac{F(P)}{F(U)}
 =\frac{1-\cos(L^2 f/2)}{L^4(1-\cos(f/2))}
 =\left[\frac{\sin(\pi/n^2)}{L^2\sin(\pi/(L^2n^2))}\right]^2 .
$$
For $n\ge2$ this ratio lies between $1-\pi^2/(3n^4)$ and $1$. The upper bound follows by telescoping $L^2$ unit phases, the lower by $\sin t\ge t-t^3/6$ in the numerator and $\sin t\le t$ in the denominator. The fine action is strictly positive. Hence a cutoff-independent strict factor less than one multiplying the fine action already fails for the actual noiseless predictor on this sequence.

For the actual outgoing noise at $z>0$, write $\lambda=I_2(z)/I_1(z)$ as in the [one-step Wilson action](connector_frame_curvature.md). The output expectation minus its value on the flat field is precisely $\lambda^4F(P)$. Dividing by $F(U)$ gives a limit $\lambda^4$ at fixed $z$, uniformly in $L$. At zero stiffness the two output expectations are equal. [Independent seam, branch and action checks](october_flux_prediction_review.md)
