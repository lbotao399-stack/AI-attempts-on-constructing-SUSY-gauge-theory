# Signed mass chords and rigorous energy residual on the native heavy two-fiber

## Native data and observable

At fixed $N=36,\,\beta=4\log36$, release the original two clock-5/6 spectator pivots, freeze the aligned AP pulses at clocks 0 and 11 and the preceding exterior, and keep their two-leaf Wilson action $5x_0+5y_0+x\cdot y$ exactly. Vary only the real Wilson mass $m$ in the AP Fourier input, replacing $7/2-\sum_i\cos p_i$ by $4+m-\sum_i\cos p_i$. Neither the link law nor its projected continuation score depends on this mass. The cofactor rows, frozen marks, transfer convention, AP reconstruction, exact Haar angular law, and the analog of each signed Ward product are otherwise unmodified. This is a local heavy-mass interval for a finite frozen native fiber, not the light mass or tuned trajectory.

## Exact signed chord, with all denominators retained

Let $I[\cdot]$ denote the true mass-independent Wilson mean on this fiber, and let $F(m)$ be any original signed numerator and $F_v(m)$ its original signed vacuum. Put $U(m)=I[F(m)]$, $V(m)=I[F_v(m)]$, and $D(m)=V(m)F(m)-U(m)F_v(m)$. Then $I[D]=0$. For fixed true score $e$ (either the full fine energy or the actual projected between-level energy), its protected contribution to the normalized row response is
\[
   J_e(m)/V(m)^2,\quad
   J_e=V I[eF]-U I[eF_v]=I[eD].
\]
This is the full frozen-row $\beta$ derivative only if $e$ is the full fine score. In the between-level calculation $e=e_{\cal H}$ explicitly.

For $m_-<m_+$, denote signed divided difference by $\Delta X=(X_+-X_-)/(m_+-m_-)$ and midpoint average by $\bar X=(X_++X_-)/2$. The exact product rule $\Delta(XY)=\bar X\Delta Y+\Delta X\bar Y$ gives
\[
 \Delta J_e=I[eD_{\rm ch}],\qquad
 D_{\rm ch}=\bar V\Delta F+\Delta V\bar F-\bar U\Delta F_v-\Delta U\bar F_v.
\]
The same mass-independent native law gives $I[D_{\rm ch}]=0$. If both physical vacua are nonzero, the complete normalized chord has numerator
\[
 I[eD_{\rm ch,norm}],\quad
 D_{\rm ch,norm}=\overline{V^2}\,D_{\rm ch}-\Delta(V^2)\bar D,
\]
and denominator $V_+^2V_-^2$. This exact equation uses the real original vacuum values, not an absolute denominator or an assumed common sign. It requires no division on a child cell. Product derivatives propagate with the same symmetric divided-difference rule applied to the quotient rows. In particular the estimates are not obtained by multiplying two different masses before evaluating each physical vacuum.

As the protected projected score $e=e_{\cal H}$ is independent of $m$, its center-even low-mode proxy $p_k$ and exact residual are the same at both endpoints. Replace $D_{j,\cal H}$ by $P_{\cal H}D_{\rm ch,norm}$ in the rigorous true-$A$ residual estimate from the previous packet, with the positive coefficient-weighted absolute envelope of the actual chord terms. Degree stays bounded for two native cofactor spectator links. The approximation then retains the physical denominator exactly, and a sign follows only if the proxy interval excludes zero by more than the signed residual bound. Cancellation of constant, even after repeated blocking, follows from the exact mean-zero identity, not from a statistical guess.

## Interval strategy

For a closed mass range, repeat the actual AP Fourier construction with interval mass, evaluating each cofactor node outward, then enclose the polynomial coefficient matrix from the 35×35 tensor stencil. For every fixed real mass the polynomial identification and actual cofactor degree still hold. Interval evaluation simultaneously encloses them for all masses; it is not an interpolation in the mass parameter. Certify the folded true score by the radial 4-ball Taylor tail, then evaluate the center-even proxy and the true signed difference. Propagate the signed vacuum and original normalized Ward products by interval operations. Stencil spacing is increased from 1/16 to 1/4 in order to reduce the inverse polynomial transform's nonphysical amplification. The cofactor-support reconstruction check remains at three independently chosen off-grid points. Numeric bounds, their width, and their exact mass ranges are recorded only after replay.

The mass difference of the free preconditioner itself can be evaluated without subtracting nearly equal propagators: $\Delta G=-G_+G_-$ for $G(m)=D_0(m)^{-1}$, because $D_0(m_+)-D_0(m_-)=(m_+-m_-)I$. In fixed momentum blocks the two inverses commute. With the fixed exterior bond perturbation $B$, $\Delta(I+GB)=-G_+G_-B$; determinant and cofactor differences can then be evaluated by the exact column replacement telescoping formula. No inverse of a potentially zero cofactor source is needed for this chord identity. The durable independent BigInt checker `check_exact_signed_protected_mass_chord.mjs` passed 2,816 signed normalized/raw chord, mean-zero, and explicit residual identities.

### Exact three-pivot transfer geometry, without a numeric sign claim

If clock 7 on the same original direction-one bond is also released, clock 6 loses its identity exterior neighbor and the native action for clocks 5,6,7 becomes $E_3=5x_0+4y_0+5z_0+x\cdot y+y\cdot z$. There are two shared temporal plaquettes. Conditional on $y$, the two wing links are independent with the same tilt vector $5e_0+y$; they are not independent under the full law. The retained Wilson weight is $e^{4\beta t}z(\beta r(t))^2$, with exact marked continuation score $e_{{\cal H},3}(t)=4t+2r(t)\ell(\beta r(t))$. Both couplings must be retained in cofactor integration. The analytic even-feature residual proof applies unchanged after replacing the coefficients 5 and 1 in the old score by 4 and 2. The third pivot is not used in the numeric mass-tube work. Its full physical cofactor and corresponding sign have not been evaluated here.

### Certified closed mass interval, original coupled pair

The executable `check_n36_signed_mass_tube_1e-12.mjs` passed with $m\in[-1/2-10^{-12},-1/2+10^{-12}]$ and the true $\beta=4\log36$ action. It ran 1,225 directed interval native cofactors and three independent off-grid checks; no sampling or interpolation in the mass variable. All six full projected score contacts, both center-even proxies, and both corresponding normalized Ward product drift signs are uniformly nonzero and agree. Positive conditioning of the exact signed normalized vacuum was certified, with $I_v\in[0.9782833680,0.9782833696]$. The quadratic proxy drift intervals are $[1.5378070,1.5394026]×10^{-32}$ for $P/I_v^2$ and $[-1.2233130,-1.2229362]×10^{-32}$ for $\widehat\delta/I_v^2$. The separately carried protected score residuals are respectively enclosed in $[-5.812,6.381]×10^{-34}$ and $[-1.667,1.216]×10^{-34}$. The quadratic proxy residual is below 5% of the physical magnitude across all signed rows and both products on the full mass interval (at the center the earlier tighter replay gave 0.20%). These mass-tube bounds do not determine a sign for each residual, nor a sign for a mass derivative, light-domain root, or ambient Ward average. The exact signed chord formulas above are independent of that limitation.

The independently executed narrower `check_n36_signed_mass_tube_1e-18.mjs` additionally isolates the nonzero sign of each of the six quadratic residuals (same sign as the contact), and both normalized product residuals: $[2.6783,3.0051]×10^{-35}$ for $P/I_v^2$ and $[-2.3179,-2.1959]×10^{-35}$ for $\widehat\delta/I_v^2$. It is useful to distinguish strict residual sign stability from the broader proxy/contact sign stability.

### Optimized direct residual; broader partial neighborhood

Moment-first contraction moves every deterministic signed energy-moment matrix through both interpolation transforms before multiplying the mass-dependent cofactor intervals. Shift the energy by its value at $t=1$ and integrate $e-p_k$ directly, not as the difference of two broad interval estimates. A separate true Taylor-tail term is applied only once using the actual global polynomial supremum bound. The free AP denominator also uses $z^2=((w-1)^2+s_p^2)((w+1)^2+s_p^2)$; the two temporal readers use the algebraically combined $[w^2-1-s_p^2]H/(2w)$, with the $t=0$ contact $1/(2w)$ retained, and the corresponding odd reader $\operatorname{sgn}(t)(r^{|t|}+r^{N-|t|})/[2w(1+r^N)]$.

At $m=-1/2\pm10^{-8}$ in the identical native pair, `check_n36_signed_mass_tube_1e-8_partial.mjs` certifies all six true row signs, both proxies' six row signs, all six direct quadratic residual signs, and normalized $\widehat\delta/I_v^2$ true/proxy negative signs. Its generalized all-products guard correctly fails at normalized $P/I_v^2$, whose true contact interval is $[-1.013,4.096]×10^{-32}$. Its direct quadratic residual in normalized $P/I_v^2$ is nevertheless strictly positive $[0.2301,5.4533]×10^{-35}$. This is a partial larger neighborhood and not a proof of the full product sign there.

For a substantially wider local range, the analytic Taylor/mean-value alternative is to calculate a forward mass jet of the actual protected score and not merely its direct interval value. If a center enclosure $J(m_0)\in C_0$ and interval derivative $J'([m_0-r,m_0+r])\subset L$ are obtained from the original rows and signed vacuum, then $J([m_0-r,m_0+r])\subset C_0+[-r,r]L$. Thus even if direct interval evaluation loses the sign, a chord-controlled sign may be certified. The same comparison projects and differentiates the true energy residual; its Taylor remainder for the integrated moment is bounded by the actual cofactor supremum, and its mass derivative tail by the same explicit supremum of the differentiated bounded-degree cofactor polynomial. This leaves the score derivative, normalization, and fixed sources unchanged. The mass-jet executable is a work in progress until a complete replay is available.

### Optimized all-products closed tube

`check_n36_signed_mass_tube_1e-9.mjs` passes all native signed row and product guards at $m\in[-1/2-10^{-9},-1/2+10^{-9}]$. The full projected physical contacts, in native order and units $10^{-18}$, lie in $[-1.916416,-1.866215],[-0.487923,-0.441520],[2.452819,2.528498],[0.978716,1.051568],[-1.185076,-1.168394],[-0.502580,-0.486210]$. The original normalized products, proxies and their direct quadratic residuals are:

| between derivative | exact marked contact | quadratic proxy | direct residual |
|---|---:|---:|---:|
| $P/I_v^2$ | $[1.2860,1.7969]×10^{-32}$ | $[1.2834,1.7938]×10^{-32}$ | $[2.5795,3.1038]×10^{-35}$ |
| $\widehat\delta/I_v^2$ | $[-1.2994,-1.1513]×10^{-32}$ | $[-1.2971,-1.1492]×10^{-32}$ | $[-2.3330,-2.1808]×10^{-35}$ |

The direct residual also has a strict sign for every physical row. Its magnitude is below 0.25% of the true contact for every row and both products throughout this tube. Unlike subtracting interval ranges computed independently, this direct method integrates the complete signed score difference before applying the mass interval and gets the small physical residual. Combined AP-kernel formulas were checked by `check_exact_mass_combined_native_AP_kernel.mjs` on 880 exact rational cases independently of the native interval replay. No ambient or mass-tuning implication.

### Mean-value certificate on the wider ±10⁻⁵ interval

`check_n36_signed_mass_forward_jet_1e-5.mjs` finished its full 1,225+3 native replay with first-order interval jets on $m\in[-1/2-10^{-5},-1/2+10^{-5}]$. This jet differentiates each combinatorial score/row contraction, including both adjacent moment transfers, the complete signed numerator, and the original signed vacuum. A separate actual cofactor polynomial bound controls the derivative of the discarded Taylor-score series; the marked Wilson law itself is independent of mass. The signed vacuum stays $I_v\in[0.9750,0.9816]$. Uniform bounds are $|\partial_m\partial_\beta(P/I_v^2)_{\rm between}|<5.899×10^{-28}$ and $|\partial_m\partial_\beta(\widehat\delta/I_v^2)_{\rm between}|<1.537×10^{-28}$ without inferring a sign of these mass derivatives.

The independent integer interval script `check_n36_mass_jet_mean_value_certificate.mjs` combines the existing outward center-value intervals with the outward derivative magnitudes, using the mean-value interval exactly. Throughout the full closed tube all six true native row-contact signs, all six quadratic proxy signs, and all six directly carried quadratic residual signs remain $-, -, +, +, -, -$. Both true products, the quadratic proxies, and the carried residuals also have strict uniform signs:

| between derivative | exact score contact | quadratic proxy | direct true residual |
|---|---:|---:|---:|
| $P/I_v^2$ | $[9.5130,21.3160]×10^{-33}$ | $[9.4930,21.2791]×10^{-33}$ | $[2.0723,3.6109]×10^{-35}$ |
| $\widehat\delta/I_v^2$ | $[-13.7920,-10.7160]×10^{-33}$ | $[-13.7663,-10.6962]×10^{-33}$ | $[-2.4772,-2.0354]×10^{-35}$ |

The independent checker verifies that all eight quadratic residuals are below 0.4% of the corresponding physical contact magnitude uniformly. This is the same two-pivot genuine Wilson coupling, fixed AP cofactor geometry and exact signed vacuum. Neither sign inequality is asserted after releasing ambient links, on the light mass domain, or along the full renormalization group trajectory.
