# A saturated two-loop safe arc with a signed radial test

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task overlap-adjoint-20261205, adjoint overlap, scalar supplier for C14 and C18. Human operator Li Botao. OpenAI Codex GPT-6.2 Sol. Input main 93846977922d4b87984a59e1c0c16c817ba5bbb0, 23 December 2026.

## A factor-two comparison for the saturated reference

Keep the physical regulator and terminal rows of the [December 16 normalization problem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_normalization_dec16.md), with the [November half-overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64), original collar, periodic gauge and space, and antiperiodic temporal spin. Use equations (4)–(7) of [the radial remainder proof](overlap_radial_remainder_cancellation_dec21.md) and the all-mode gap of [the safe-arc optimization](overlap_terminal_safe_arc_optimization_dec21.md) with \(b\ge3\), \(N=32b\), and \(35/36\le c\le1\). These formulae retain the complete saturated reference factor \(F_b\). The actual top law continues to use its own complete physical terminal coefficient.

Write \(x=\theta/\pi\), \(z=\pi x/2\), \(y=z/32\), and \(s_b=(b+1)/(2b)\). Divide the perturbation of Weyl Haar by its value at resonance. Substitution in the exact formulas for \(F_b,W_1\) gives

$$
 \frac{F_b(\theta)e^{-cW_1(\theta)}}{F_b(0)e^{-cW_1(0)}}
 =\left(\frac{\sin z}{z}\right)^4
   \big[(y\cot y)^2+s_b^2 y^2\big]^2
       \exp\!\big[c\pi^2(x^2/2-x^3/3)\big].                     \tag{1}
$$

At zero use the continuous value. In particular both resonant charged quartets are retained in (1). A single rational certificate gives

$$
 \boxed{\qquad
 \frac45\ \le
   \frac{F_b(\theta)e^{-cW_1(\theta)}}{F_b(0)e^{-cW_1(0)}}
 \ \le\frac85 \qquad(0\le\theta\le\pi).
 \qquad}                                                       \tag{2}
$$

The certificate uses the 1024 equal closed cells in \(x\), \(333/106<\pi<355/113\), and \(0<s_b\le2/3\). On each cell the minimum of \(\sin z/z\) is at the larger \(z\), since \(z\cos z-\sin z\) decreases from zero. Its alternating series through the \(z^6\) term bounds it from below, and through \(z^8\) from above. The brackets \(1-y^2/2\le y\cot y\le1\) follow from \(\sin y\le y\), \(\cos y\ge1-y^2/2\) and \(\tan y\ge y\). Use \(1-y^2/2\) evaluated at the larger \(y\) for the lower bracket, and \(s_b^2y^2\le4y^2/9\) at the larger \(y\) for the upper bracket. The exponent is increasing in \(x\); use the endpoint bounds with the corresponding bounds on \(\pi,c\). For an upper exponent \(u<2\) the positive exponential series through degree 16 has tail at most \(u^{17}/[17!(1-u/18)]\). Lower bound the exponential by the same partial sum at the lower exponent. The companion checker verifies the resulting two rational inequalities on every cell.

Let \(q(\theta)d\theta\) be the probability with the saturated density of [#718](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/718). For \(S=[\pi/3,2\pi/3]\) the same cells give the stronger mass bound \(q(S)\ge3/8\). For this check multiply the cell enclosures for (1) by enclosures for \(\cos^2 z\). Use the alternating cosine series through degree six at the upper \(z\), clipped below at zero, and through degree eight at the lower \(z\). Cosine is decreasing on the range and nonnegative on the actual interval. Round the density brackets outward to millionths. Integrate the lower bracket over the part of each cell inside \(x\in[1/3,2/3]\) and the upper bracket over its complement. The checker verifies that five times the arc lower integral is at least three times the complement upper integral, which gives \(q(S)\ge3/8\). The ratio cancels the constant change of variable from \(\theta\) to \(x\).

Equation (2) also gives bounded-perturbation factor 2 instead of 125 in the logarithmic-Sobolev argument of [#716](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/716), §4. In the convention of that proof the actual probability of \(S\) is at least \(3/8-\sqrt{I_b^{\rm top}}\) when the marginal relative Fisher information is finite.

The two-loop choice in #718 lies in this interval. More generally, the constant-background two-loop formula of [#677](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/677) gives \(c=1-3/(\pi^2\beta)\) when the reference uses \(g^2=4/\beta\) and \(g_{\rm tHooft}^2=2g^2\). This lies in the interval for \(\beta\ge108/\pi^2\). The complete lattice remainder below always includes the difference from this reference.

## One signed pairing under the actual top law

Define the solution of the one-dimensional test equation by

$$
 k(\theta)=\frac{\int_0^\theta [\mathbf1_S(u)-q(S)]q(u)\,du}{q(\theta)} .
$$

The numerator also equals minus the tail integral. Thus its absolute value is at most the lesser of the two tail masses on either side. In particular \(|k(\theta)|\le2(\pi-\theta)\) by (2), since the Weyl Haar density is decreasing. At zero it tends to zero by the left-end integral. It is continuous and piecewise differentiable at the arc boundaries.

Let \(X\) be the physical radial opening of #718 with \(X\theta=1\), and \(H_{b,c}\) the complete residual after subtracting the saturated reference potential. By (13) of that proof, \(XH_{b,c}\) is the full radial divergence relative to the actual weight with the reference score subtracted. Weighted Haar integration by parts gives exactly

$$
 P_b^{\rm top}(S)=q(S)-E_b^{\rm top}[k(\Theta_b)XH_{b,c}].      \tag{3}
$$

Indeed \(k'+kq'/q=\mathbf1_S-q(S)\) in the weak sense, while the actual expectation of \(k'+k(q'/q+XH_{b,c})\) is zero. At a zero of the physical weight use the undivided derivative \(X(\rho_b)-\rho_b\partial_\theta\log(F_be^{-cW_1})\) with \(\rho_b\) the Haar density of the full top law, and divide neither by \(\rho_b\) nor by the vacuum Pfaffian in the integral. At each finite cutoff the smooth physical density is bounded on the compact Haar configuration space and extends by zero at the boundary of the smooth collar. In the link-to-holonomy coordinates its radial derivative is a bounded single-link directional derivative at fixed axis on the regular set. Cut off \(k\) at both endpoints, apply the weak identity and pass to the endpoints using \(k=O(\theta)\) at zero and \(k=O(\pi-\theta)\) at \(\pi\). The density bound need only hold at each cutoff for this exact identity. The reference derivative is bounded up to the endpoints after removing the shared Haar derivative. Thus (3) only asks for a signed pairing of the complete physical derivative. It also applies if its quadratic Fisher estimate is ineffective.

## Original massless vacuum bound

Use the actual and flat least terminal singular values of [#720](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/720), denoted \(a_b\) and \(a_b^{\rm fl}(\Theta_b)\). On \(S\) the flat bound is \(a_b^{\rm fl}>1/124\), so every field in \(S\) with \(a_b\le1/248\) pays more than \(248^{-2}\) in squared downward displacement. Write \(\mathcal S_{b,*}\) for the full scalar prediction budget of [#722](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/722), equation (6), with all variances of discarded conditional means. The displacement mean is at most this budget. Equations (2)–(3) now give

$$
 P_b^{\rm top}\{a_b>1/248\}
\ge \frac38-E_b^{\rm top}[k(\Theta_b)XH_{b,c}]
                    -61504\,\mathcal S_{b,*}.                   \tag{4}
$$

An upper bound \(3/16\) on the sum of the two errors supplies a fixed probability at least \(3/16\). There is also a direct original-vacuum inequality. With \(Y=\mathcal Z(t_b)/Q(t_b)\), define the signed radial integral \(\mathscr R=Y E_b^{\rm top}[k(\Theta_b)XH_{b,c}]\) and \(\mathscr S=Y\mathcal S_{b,*}\). Each is an undivided integral in original massless vacuum units. By the contact identity of [#749](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/749), \(Y P_b^{\rm top}\{a_b>1/248\}\le248^{2M}\) for \(M\) fixed quartet slots. Multiplying (4) by \(Y\) and using this upper bound gives

$$
 \boxed{Y\le\tfrac83\big[248^{2M}+\mathscr R+61504\,\mathscr S\big].} \tag{5}
$$

A uniform finite upper bound on the signed integral and the full original-vacuum prediction budget suffices in (5). It is unnecessary for them to be small. A two-loop estimate of those same quantities must include the complete collar and saturated coefficients, including every terminal image, and the discarded-mean terms of the scalar prediction. The translated factor \(\beta^{-3/50}\) would make a uniformly bounded remainder amplitude vanish. A term that persists after multiplication by that factor requires at least compensating \(\beta^{3/50}\) growth. The extensive clipped-pressure error controls neither the signed radial pairing nor an individual low quartet.

In (3) all configurations retain their physical weight, including thermal resonance and charged saturation. An accidental kernel in \(S\) pays the squared displacement in (4). Equations (4)–(5) use a single physical safe-arc route. The new numerical bound applies to the reference. The two interacting error estimates, the full source hierarchy, coupled trajectory, and gate closure remain open.

Replay from the repository root:

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_saturated_radial_arc_dec23.py
