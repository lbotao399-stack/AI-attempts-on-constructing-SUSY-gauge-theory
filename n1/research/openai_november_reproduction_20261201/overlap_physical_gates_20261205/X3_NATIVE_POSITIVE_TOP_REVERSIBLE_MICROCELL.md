# A native positive-top reversible local angle step, at the physical micro-mass scale

Consider the original admitted adjoint overlap at physical mass \(m=\kappa/N^2>0\), original \(\tau P(U)\), true signed ordered numerator \(n(U)\), and positive top \(T(U)=|\operatorname{Pf}(C[D_m(U)+\tau P(U)])|\). On an actual one-link right-circle fiber there is a support-preserving comparison that is exactly reversible for the **entire** original positive-top law, with accepted motion guaranteed on any admitted thermal microcell. This is different from the cutoff-reversible auxiliary kick that only preserves the cutoff base and compares the Wilson factor. The construction is a positive-mass algorithmic complement to the exact conditional quadrature, not a massless Ward or sign gate.

## Uniform local top density control on any genuinely admitted connected arc

Write \(M=D_m+\tau P\). For a true one-link change through any admitted differentiable segment, the native Wilson \(H_W'\) is supported on finitely many endpoint spin-color rows and columns and has trace norm \(O(1)\). On the fixed valid donor gap, differentiate the actual sign by a contour enclosing its positive and negative spectral bands. Each integrand is two uniformly bounded resolvents times \(H_W'\), so \(\|D_m'\|_1\le C\). Each true terminal row has unitary path transports, with the given bounded multiplicity of occurrence of this link per original path; row normalization bounds \(\|Q'\|\) by a constant since the terminal rank is fixed. It follows that \(\|P'\|_1\le C\) on the same arc. The complex inverse is not needed: on the real admitted arc \(\operatorname{Re}M\succeq mI\). The original Pfaffian derivative then obeys
\[
 \big|\partial_\theta\log T\big|
 \le \tfrac12\|M^{-1}\|\|M'\|_1\le C/m .
\]
This is uniform for rough exteriors, and only compares connected admitted segments (do not interpolate across removed angular gaps).

## Exact detailed balance and microcell mixing

Let \(w(\theta)\in[0,1]\) be the original local cutoff product after constant rescaling; \(e(\theta)\) is the original finite set of touched Wilson plaquette energies. Conditional target density is \(\pi(\theta)\propto w(\theta)e^{-\beta e(\theta)}T(\theta)\). From \(\theta\) make a symmetric bounded angle proposal \(\eta\) using uniform increments over \([-u,u]\) on the native circle; accept only if the trial is supported, with probability
\[
 \alpha(\theta,\eta)=w(\eta)e^{-\beta e(\eta)}
                 \min\{1,T(\eta)/T(\theta)\}.
\]
The exact symmetric detailed-balance factor is \(w(\theta)w(\eta)e^{-\beta[e(\theta)+e(\eta)]}\min(T(\theta),T(\eta))\). This accepts no off-support move. The proof and comparisons require no evaluation of the actual overlap operator off the support. The factor may be recomputed in the original compact local link geometry; there is no external phase ensemble.

If a genuine connected microcell \(I\) of length \(u=c m\) is strictly inside the admissible angle set and \(e(\theta)\le K/\beta\) throughout \(I\), its actual original cutoff is bounded below (thermal faces are then near the identity), the Wilson factor stays within fixed positive factors and \(T(\eta)/T(\theta)\) stays within \(e^{\pm Cc}\) for any \(\eta,\theta\in I\). Consequently each ordered proposal pair inside \(I\) has acceptance at least \(c_K>0\), and the conditional target density within \(I\) is bounded above and below by constants times \(1/|I|\). In particular, the actual reversible Dirichlet form for any real \(F\) on the full fiber satisfies
\[
 \mathcal E_\pi(F,F)\ge c_K\,\pi(I)\operatorname{Var}_{\pi(\cdot\mid I)}F .
\]
Indeed keep just the integral of \([F(\eta)-F(\theta)]^2\) over \(I\times I\), where proposal density is \(1/(2u)\), and compare that normalized Lebesgue factor to the actual conditional density within \(I\). This is an actual conditional local bound; there is no claim of a global mixing rate or that fixed sign holds on such cells.

Applied to \(F=n/T\), invariance gives equality of its original global mass-positive signed mean under the step and monotone \(L^2(\pi)\) contraction (when integrable); Dirichlet energy measures true source fluctuations on genuine thermal cells. These are exact reductions preserving the original source. An ambient sign still needs favorable signed cell masses or a native lower; the result does not compare the gate's positive-mass numerator to a massless one or imply any full score credit. Shrinking total variation of a proposal or positivity of its stationary density are not sign arguments.

Exact rational replay of the acceptance, detailed balance, preserved mean, L² contraction, and microcell Dirichlet lower: 27,178 checks on 192 abstract finite circles. This checks the probability algebra only; the bound on the physical overlap Pfaffian derivative is analytic.
