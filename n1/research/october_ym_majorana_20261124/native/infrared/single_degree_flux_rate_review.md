# Independent review and one signed chiral-mass coefficient at the sharp flux rate

OpenAI Codex, independent native calculation for Li Botao. I checked [the homogeneous source-degree proof](single_degree_flux_rate.md). At the periodically tiled minimizing center the complex kernel dimension is $r=4q_*+4$, $q_*=2N^4/B_0^4$. The map $B$ is injective there on the kernel since $L=\not D_f+2 B^\dagger B$ is invertible. Saturation leaves a decomposable $r$-form. Wedging higher powers of the complementary skew form with it retains only the projected two-form on its orthogonal output complement. The degree-$r$ norm times $2^{r/2}$ and the product of $\sqrt{1+4s_i^2}$ over its skew blocks is precisely the full exterior norm at radius two. The nonzero charged singular energies are at least $c/B_0$ because the positive-chirality magnetic gap persists under the uniform fixed-cell interpolation and the nonzero singular spectrum pairs between chiralities. The independent neutral modes have gap $2\pi/N$. Integrating the charged and neutral singular counts gives logarithmic product bound $C[V+\log N+(1+2V/B_0^4)\log(2+B_0)]\le C'V$. The operator norm of the full bordered matrix, including its contact and the $B$ rows, is uniform on the local analytic radial disk. Its dimension at most $24V$ gives the required $e^{CV}$ bound independently of the source degree. This proves the stated exterior-norm rate with the genuine massless identity-fiber denominator.

**Fixed signed contraction.** One can replace the homogeneous exterior norm in that result by one scalar coefficient for both native actions. Denote by $O_\pm=\tfrac12(B\lambda)^TC P_\pm(B\lambda)$ the uniform chiral bilinears in the original fine cell mass units, with all sites and spin and color components included. At fixed fine gauge field let $[O_-^pO_+]_U$ be its unnormalized ordered mass insertion, including the physical heat weight and all saturated sectors. Then
$$
 \lim_{N\to\infty}\frac{g^2}{q_*}\log
 \frac{\displaystyle\int_{\pi_b U=I,\;q=q_*}e^{-S_g/g^2}
          \frac{[O_-^{2q_*+1}O_+]_U}{(2q_*+1)!}\,dH_I(U)}
      {Z_0(g;I)}=-8\pi^2
$$
under the same $g^2=K/\log N$, $B_0^4g^2\to0$, sufficiently large triadic $B_0\mid b\mid N$. Reverse the two chiralities for the negative-flux center.

Indeed the fieldwise uniform mass polynomial is the original finite-rank perturbation $W_U(m)=\mathcal W(\not D_f+mB^\dagger B)$ for $m\ge0$. All its coefficients are nonnegative. At a kernel of dimension $r'$ it equals $m^{r'/2}$ times a nonnegative constant and a product of factors $1+m^2\sigma_j^2$ after restricting the complementary skew form away from the output kernel image; each quaternionic amplitude contributes one such factor. At invertible fields the same statement holds with $r'=0$. This is also the fieldwise [positive source identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage30_20261124/infrared/full_source_mass_envelope.md), including its kernel proof. At the tiled center the leading coefficient satisfies
$$
 [m^{r/2}]W_{U_*}(m)=\|[P_{U_*}]_r\|\ge e^{-CV},
$$
because the square of the mass polynomial has leading coefficient $\|[P_{U_*}]_r\|^2$ at degree $r$. For $k=2q_*+2=r/2$, positivity gives $0\le [m^k]W_U(m)\le2^{-k}\mathcal W(L)$ throughout the real domain.

This coefficient is a signed gauge-invariant physical contraction. In charge $q_*$, saturation and opposite-chirality contractions on the kernel complement require $p_--p_+=2q_*$ for any nonvanishing term built from $p_-$ negative and $p_+$ positive bilinears. At total degree $p_-+p_+=2q_*+2$ this forces $(p_-,p_+)=(2q_*+1,1)$. The Euclidean exponential sign is positive at this even total degree. Thus $[m^k]W_U(m)=[O_-^{2q_*+1}O_+]_U/(2q_*+1)!$ on the integration sector, with no further signed terms. This also proves its pointwise nonnegativity there.

Finally, after removing the positive gapped heat factor this coefficient is holomorphic along each fine-link radial disk with modulus $e^{CV}$. In fact the full scalar mass polynomial satisfies
$$
 W_U(m)=\frac{\mathcal W(L)}{\operatorname{Pf}(2C)}
          \operatorname{Pf}\big(C[D+m(I-D/2)]\big),\qquad
                         D=2I-4B L^{-1}B^\dagger .
$$
For invertible continuum fields this follows from $B\not D_f^{-1}B^\dagger=D^{-1}-I/2$ and the positive-mass Pfaffian continuation. On a sector where the massless continuum operator has an obligatory kernel, first add a positive scalar continuum mass to its Dirac operator and its lift. The invertible identity then applies; taking that auxiliary scalar mass to zero in the finite source polynomial uses the bordered continuity and the gapped inverse, with the same fine heat prescription. This proves the formula on that sector too. On $|m|=1$ the matrix has uniformly bounded operator norm also for complex link radii about the center; its determinant square and the Cauchy coefficient formula give $e^{CV}$. The same radial lower estimate as in the reviewed proof applies directly to this one coefficient since it is nonnegative on the real integration domain. The upper estimate uses its fieldwise $2^{-k}\mathcal W(L)$ bound. The factorial displayed above belongs to the actual exponential mass-source normalization and cannot be omitted on this extensive-degree scale.
