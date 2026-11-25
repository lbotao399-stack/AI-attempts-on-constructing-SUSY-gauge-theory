# The physical massive charge-one ensemble at the optimal core scale

Fix the physical side $\ell$, with $3\mid N$, and use either fundamental-admissible native action. Write $s_N=\inf_{q=1}S_g$ for its unit-coupling charge-one action infimum. Use the original periodic adjoint Majorana weight $\mathcal W(\not D+m_N)$ at a positive mass $0<m_N\le1$ in fine units, the normalized product Haar measure, and the charge-one constraint. Denote its integral including $e^{-S_g/g_N^2}$ by $Z_{m_N,1}(g_N)$. If
$$
     N^2 g_N^2\,[N^4\log N+|\log m_N|]\longrightarrow0,
$$
then
$$
 \begin{split}
 -g_N^2\log Z_{m_N,1}(g_N)&=s_N+o(N^{-2}),\\
 \limsup_{N\to\infty}N^2g_N^2\log\Pr_{m_N,1,g_N}
          \{S_g\ge s_N+t/N^2\}&\le-t\qquad (t>0).
 \end{split}                                                    \tag{1}
$$
This includes every fixed positive physical mass $m_N=a m_{\rm phys}$, where $a=\ell/N$, and every positive polynomially vanishing fine mass when $g_N^2 N^6\log N\to0$. The same result holds for the [complete covariant cell-source norm](../../../stage30_20261124/infrared/full_source_mass_envelope.md) at $F=B,t=2$, omitting $|\log m_N|$ from the hypothesis. The [sharp classical estimate](charge_one_optimal_lattice_scale.md) then bounds the physical half-energy radius above and below by fixed positive constants times $\ell/\sqrt N$ with probability tending to one at the exponential speed in (1). The centered, rescaled shifted and unshifted energy densities converge in probability in $L^1(\mathbb R^4)$ to $48/(1+|y|^2)^4$.

**Massive determinant at bounded action.** Put $V=N^4$. On charge one the full singular counting function of $\not D$ is twice the [positive-chirality count](../../../../chiral_spectral_count.md) plus four. On $S_g\le C_0$ this bounds the count up to $b$ by $C_{C_0}(1+Vb^4)$ for all $b\ge0$. Integration against $2tb e^{-t b^2}\,\mathrm db$ gives
$$
  \operatorname{Tr} e^{-t\not D^\dagger\not D}\le C_{C_0}(1+Vt^{-2}).
$$
The short-time subtracted proper-time integral is bounded in absolute value by $CV$, uniformly in $0<m\le1$, by the [original heat prescription](../../../../fermion_refinement.md). The remaining integral is nonnegative. On $S_g\le C_0$ its absolute value is bounded by $C_{C_0}\int_1^\infty e^{-tm^2}(1+Vt^{-2})\,\mathrm dt/t\le C_{C_0}(V+|\log m|)$. Consequently $\mathcal W(\not D+m)\le e^{CV}$ everywhere and $\mathcal W(\not D+m)\ge\exp[-C_{C_0}(V+|\log m|)]$ on the bounded-action subset. The complete cell-source norm equals $\mathcal W(L)$ and obeys both bounds $e^{\pm CV}$ everywhere.

**A neighborhood of a true near minimizer.** Choose a charge-one field with $S_g\le s_N+N^{-4}$. The sharp classical upper yields $S_g\to8\pi^2$, so the [filter theorem](covariant_filter_coercivity.md) makes all its face chords tend uniformly to zero. In the rooted tree gauge independently perturb each of the $3V+1$ free links by a translated Haar ball of radius $N^{-8}$. The whole cube remains strictly admissible with unchanged charge. The fixed local polar comparison changes unshifted cell curvature and its needed covariant derivatives by at most $C N^{-8}$. The same bound holds for shifted cell curvature and each corner filter. Indeed a unitary path variation costs at most its length times the edge/potential variation, its covariantly translated derivative adds an integrated curvature, and the polynomial transport factors are summable against both exponential kernels. Since all these tensors are bounded in cell units, the absolute change of $S_g$ is at most $C VN^{-8}=C N^{-4}$. These bounds hold uniformly at arbitrary centers with the common small face margin. [Perturbation on the actual radial charts](physical_chiral_curvature_deviations.md) · [Shift and transport kernels](../../../../gauge_block.md)

The normalized Haar volume of the cube is at least $(cN^{-8})^{9V+3}$. Applying the preceding fermion lower bound throughout it yields
$$
 Z_{m_N,1}(g_N)\ge \exp[-(s_N+C N^{-4})/g_N^2-C(V\log N+|\log m_N|)].
$$
The full sector integral is at most $\exp[CV-s_N/g_N^2]$, and restriction to the event in (1) replaces $s_N$ in this upper bound by $s_N+t/N^2$. Division proves (1). The [BPST density theorem](physical_bpst_weyl_limit.md) applies uniformly along these asymptotically minimizing fields by its sequential conclusion. Charge minus one follows by an orientation-reversing coordinate permutation. The ensemble hypotheses here are simultaneous cold couplings. The fixed logarithmic physical trajectory falls outside (1).
