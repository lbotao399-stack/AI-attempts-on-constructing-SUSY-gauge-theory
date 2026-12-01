# An all-orientation Wilson plaquette insertion on every period

Issues 85 and 149, October frame tails in the Wilson–Majorana vacuum. Li Botao and OpenAI Codex. On the gauge torus of side $N$ let $Z_{\mathrm A}(b)$ be the oriented bare partition with all four fermion seams antiperiodic, original dimensionless plaquette prices $Y_P=1-\operatorname{tr}_{\mathbf 2}U_P/2$, and action $\sum_P b_PY_P$. For every independent choice $0\le s_P<\beta$ on **all** plaquettes, put $b_P=\beta-s_P$. In the [physical transfer mass interval][transfer],
$$
 \frac{|Z_{\mathrm A}(b)|}{Z_{\mathrm A}(\beta)}
 \le \prod_{P\;\mathrm{faces}}c_\beta(s_P),\qquad
 c_\beta(s)=e^s\frac{I_1(\beta-s)/(\beta-s)}{I_1(\beta)/\beta}
 \le (1-s/\beta)^{-3/2}.                                                \tag{1}
$$
Here $I_1$ is the modified Bessel function of order one. The estimate is finite-volume and includes odd periods.

**One coordinate.** Choose an axis as transfer time. At slice $t$ write $A_t=(v_tF_m^{\rm can})^{1/2}$, where $v_t$ is multiplication by the spatial Wilson weight with that slice's own coefficients and $F_m^{\rm can}$ is the full positive canonical Fock density. Let $K_t$ be the tensor product of the central convolutions by $e^{-b_PY_P}$ on the time slab from $t$ to $t+1$. Each one-link convolution is positive by its positive Bessel eigenvalues, and all operators preserve the neutral Hilbert space. All three spatial fermion seams remain antiperiodic in $F_m^{\rm can}$ and temporal closure gives the ordinary trace in the chosen axis. The [canonical transfer][canonical] and the [individual electric plaquette kernels][transfer] yield the cyclic trace with slabs $A_tK_tA_{t+1}$, up to a common scalar independent of $b$. Indeed the two factors at each time slice multiply to the original spatial gauge and fermion weight. Every convolution here includes the original plaquette constant $e^{-b_P}$.

Let $b^{t,\epsilon}$, for $\epsilon=0,1$, copy the electric coefficients of slab $t$ to every slab, and the spatial plaquette coefficients of slice $t+\epsilon$ to every slice, preserving all transverse coordinates. Schatten Hölder for the cyclic trace, and then for the two factors of each slab, gives
$$
 \begin{aligned}
 |\operatorname{Tr}\prod_t A_tK_tA_{t+1}|
 &\le \prod_t\|A_tK_tA_{t+1}\|_N\\
 &\le \prod_t\|A_tK_t^{1/2}\|_{2N}\,\|K_t^{1/2}A_{t+1}\|_{2N}\\
 &=\prod_{\substack{t\;\mathrm{slices}\\\epsilon\in\{0,1\}\;\mathrm{endpoints}}}
       [\operatorname{Tr}(A_{t+\epsilon}K_tA_{t+\epsilon})^N]^{1/(2N)} .
 \end{aligned}                                                          \tag{2}
$$
In the final product $t$ ranges over all $N$ slices. The trace in each factor is exactly the partition of $b^{t,\epsilon}$ in the same units as the original trace. All $2N$ root exponents sum to one, so the common scalar cancels against $Z_{\mathrm A}(\beta)$. The integral kernel factors are bounded canonical multiplication operators and convolution by smooth kernels on finite products of compact groups; the displayed Schatten norms are finite. No fractional power of a period or fermion boundary identification is involved.

**All four coordinates.** Repeat (2) for each coordinate as thermal time, using the [original all-antiperiodic seam transfer][seam]. Each new copying operation preserves constancy in every previous coordinate. Index the six plaquette orientations by unordered pairs of distinct positive coordinate directions, and index a positive plaquette by its starting site. The final field of coefficients consists of six constants. For orientation $o$, its constant is the original $b_P$ at the site whose $i$th coordinate is $t_i$ if $i$ is incident to $o$, and $t_i+\epsilon_i$ modulo $N$ otherwise. Here each pair $(t_i,\epsilon_i)$ is uniformly averaged over the $2N$ choices in (2), independently over axes. Hence for each fixed orientation its original site is uniform on all $N^4$ sites. Different orientations can select dependent sites.

For an array of six constants, lower the couplings from $\beta$ to those constants one orientation $o$ at a time. Choose an incident axis of $o$ as thermal time for that step. The preceding modifications are constant by orientation, so every slab has one common positive transfer $AKA$. On the spatial link for orientation $o$ its electric stiffness is still $\beta$. Lowering it to $\beta-s_o$ amounts to inserting in the convolution its positive relative Fourier multiplier of norm $c_\beta(s_o)$, by the [Bessel quotient (3)–(4)][transfer]. Every other electric convolution is unchanged and commutes with this multiplier. Taking tensor products and the neutral subspace bounds the new common slab above by $c_\beta(s_o)^{N^3}AKA$ as a quadratic form. The min–max principle bounds the trace of its $N$th power by $c_\beta(s_o)^{N^4}\operatorname{Tr}(AKA)^N$. Multiplication over the six orientations therefore bounds the ratio for the six constants by $\prod_o c_\beta(s_o)^{N^4}$. In the geometric mean from (2), the uniform site of each orientation counts each original $\log c_\beta(s_P)$ with coefficient one. This proves (1).

**Original negative-mass vacuum and rows.** Take $m=-12/(25\beta)$, $\beta=4\log N/K_0$ with fixed $K_0>0$, $3\mid N$, and $0\le s_P\le(1-\gamma)\beta$ with fixed $\gamma>0$. For the physical thermal absolute bare probability, [inhomogeneous angular comparison (1)](inhomogeneous_angular_frame_tails.md) at $b$ and $\beta$ gives
$$
 \mathbb E_{\rm abs}\exp\!\left[\sum_{P\;\mathrm{faces}}s_PY_P\right]
 \le (1+Ce^{-c_\gamma\beta^2})\prod_{P\;\mathrm{faces}}c_\beta(s_P).
                                                                            \tag{3}
$$
For an absolute undivided two-row coefficient with unit vectors at distance $t'$, divided by the original signed vacuum, the same product has prefactor $C\beta(1+c/\beta)^{-t'}$ for any fixed $0<c<29/100$, by [the two-star cofactor comparison](inhomogeneous_two_star.md). Both statements hold simultaneously for every mask size and placement. In particular, for any sequence of nonempty sets $S$ and any fixed $0<\delta<2$, (3) and Markov's inequality give
$$
 \limsup_{N\to\infty}
 \frac{1}{\beta|S|}\log\Pr_{\rm abs}(Y_P\ge\delta\text{ for every }P\in S)
 \le-\delta .
$$
Indeed taking $s_P=(1-\gamma)\beta$ on $S$ gives at most $-(1-\gamma)\delta-3\log\gamma/(2\beta)+o(1)$ after division, for each fixed $\gamma$ before sending $\gamma\downarrow0$. This replaces the half-stiffness loss for mixed orientations in the [October active-frame witness bound](inhomogeneous_angular_frame_tails.md). The remaining Ward sign depends on the electric and magnetic products on the retained event.

[transfer]: ../wilson/signed_window/temporal_plaquette_transfer.md
[canonical]: ../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
[seam]: ../wilson/signed_window/critical_mass_all_ap_reflection.md
