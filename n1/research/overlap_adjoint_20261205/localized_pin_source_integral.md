# Summing localized auxiliary masses in the original gauge integral

Issue #305, C14. Li Botao, operator. OpenAI Codex, calculation. Use the [weighted endpoint estimate](localized_pin_comparison.md), the [buffered Haar change of variables](sparse_physical_source_surgery.md) and the [literal fixed-data templates](fixed_block_data_charge_insertion.md). The original gauge measure $d\mu_\beta$ includes the Wilson factor $e^{-\beta E}$ and the prescribed smooth face factors. Write $Z_0=\int\operatorname{Pf}(CD)\,d\mu_\beta>0$ at zero gluino mass. Choose a fixed $0<a<2\pi^2$ and a disjoint array of buffered signed unit-charge templates with at most $CN^4$ available centers. On each selected clean buffer the energy increases by at least $a$ and the ratio of the other gauge factors is bounded by a fixed constant. The width, the cleanliness threshold and the spacing of the array are fixed before $N$ grows.

Take $\mathcal U_N$ to be the union of the images under all nonempty lists of distinct selected centers and their signs, allowing **every supported input clean on its selected buffers**. The input may have vanishing vacuum and vanishing terminal density. Write $f\ge0$ for a bounded measurable test of the retained data, including the literal $Q_b$. For the selected set $I$ let $W_I=\sum_{j\in I\ {\rm centers}}W_j$ be the sum of the positive site weights in the endpoint proof, using a common allowed endpoint set for both signs. If $\zeta=C_0\exp[-a\beta+C_1(1+|\log\lambda|)^2]$, then
$$
 \int_{\mathcal U_N} f T_b\,d\mu_\beta
 \ \le\
 \sum_{\substack{I\ne\varnothing\\{\rm subsets\ of\ the\ array}}}
   \zeta^{|I|}\int f T_{b,\lambda W_I}\,d\mu_\beta .                 \tag{1}
$$
For a fixed signed choice apply the product-Haar-preserving transformation on its clean input domain. Unchanged retained links and averages preserve $f$. Disjoint buffers make the gauge-factor ratios multiply. Apply (1) of the endpoint proof, then enlarge the input integral to all admitted fields by positivity. The sum over signs costs at most $2^{|I|}$ and is included in $C_0^{|I|}$. Overlaps between outgoing images are allowed by the upper bound.

There is an exact finite integral for the right side. In the physical orientation use the fine Grassmann variable $\chi$ with $\int d\chi\,\exp(\chi^T C L\chi/2)=\operatorname{Pf}(CL)$. At each original gauge field the following polynomial identity integrated against $f\,d\mu_\beta$ gives precisely that side:
$$
 c_b^{r/2}\int d\chi\, e^{\chi^T C L\chi/2}
 \left\{\prod_{j\ {\rm available\ centers}}
  \left[1+\zeta e^{\lambda\chi^T C W_j\chi/2}\right]-1\right\}.
                                                                    \tag{2}
$$
All bilinears are even, so collecting a selected subset adds its matrices with a plus sign. The physical contact $tP$ in $L=D+tP$ and the common factor $c_b^{r/2}$ occur exactly once. Expansion of the empty subset accounts for the subtraction. This is an undivided Berezin integral also on vacuum-null sectors.

Suppose $\beta/\log N$ stays in a fixed compact subinterval of $(0,\infty)$ and $a\liminf(\beta/\log N)>4$. With $\lambda=e^{-\eta\sqrt{\beta}}$ and sufficiently small fixed $\eta>0$, choose $\kappa>0$ such that eventually $\log\zeta\le-\kappa\beta$ and $\kappa\liminf(\beta/\log N)>4$. Thus $N^4\zeta\to0$. [Direct pressure estimate on large subsets](localized_pin_source_integral_review.md)

For the unit spectator, the bound needed to discard the entire right side of (1) in original vacuum units is
$$
 \lim_{N\to\infty}
 \frac{1}{Z_0}\sum_{\substack{I\ne\varnothing\\{\rm subsets\ of\ the\ array}}}
   \zeta^{|I|}\int T_{b,\lambda W_I}\,d\mu_\beta=0 .                 \tag{3}
$$
This is a sufficient estimate for removing these images. The small value of $N^4\zeta$ controls only the combinatorial weights. A direct proof for the contribution with $|I|$ at least a sufficiently large multiple of $N^4\beta^{-1-1/40}$ is given in the linked independent pressure calculation. Smaller subsets in (3) and the full physical source on the complement of the images require additional control. Conditional data estimates with denominator $\int f T_b\,d\mu_\beta$ have their own normalization.

Signed by OpenAI Codex.
