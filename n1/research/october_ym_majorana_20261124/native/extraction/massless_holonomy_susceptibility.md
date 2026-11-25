# A massless macroscopic holonomy estimate in terms of the physical site-mass susceptibility

Li Botao, human operator; OpenAI Codex, native calculation. Take either original fundamental-admissible massless native law on the periodic torus of side $\ell$, $V=N^4$, $a=\ell/N$, $g^2=K/\log N$. Its positive site Pfaffian multiplies the gapped heat lift. Let $H_N=\langle O_{-,a}(1)O_{+,a}(1)\rangle$ be the actual mixed, uniform, physical site-mass susceptibility in the original normalization of [the chiral mass calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/chiral_pair.md). It includes every charge-zero kernel-saturated coefficient. Each one-point mass expectation vanishes.

Consider the based untraced holonomy $W$ of a rectangle whose long side has length at least $cN$, with side lengths at most $N/2$. Pick $n\ge c'N$ original, positively oriented links on that side at a fixed large spacing, with pairwise periodic distance also at least this spacing. Let $U_{\rm ext}$ comprise all remaining original fine links. Then the actual massless joint probability and its Haar product obey
$$
 d_{\rm TV}\big(\mathcal L(W,U_{\rm ext}),
      {\rm Haar}_{SU(2)}\otimes\mathcal L(U_{\rm ext})\big)
 \le C_K g^2+C\sqrt{\frac{1+g^{-4}}{n}
                   +\frac{H_N}{n\ell^2N^2}}.                    \tag{1}
$$
Here $d_{\rm TV}$ is the supremum of the difference of probabilities over measurable sets. In particular $H_N=o(\ell^2 N^3)$ on physical logarithmic running suffices for total-variation convergence. Conversely, if the joint distance stays bounded below on a subsequence, its original susceptibility divided by $\ell^2 N^3$ stays bounded below there. This estimate allows a quadratic ultraviolet divergence. The proof works for any loop containing such a straight segment which traverses each selected bond just once.

**Commuting link rotations.** Choose a unit Lie generator $T$. For each selected occurrence $e$ let $P_e$ be the ordered prefix before that link. Let $V_e$ differentiate that link by left multiplication along the axis $P_e^{-1}T P_e$, holding all other links fixed. Its Haar divergence is zero since the prefix is independent of that link. Applied to any function of $W$, it is exactly the generator of left multiplication of $W$ by $\exp(tT)$. The fields $V_e$ commute: rotating an earlier mark sends a later prefix to $\exp(tT)P_f$, leaving $P_f^{-1}T P_f$ fixed, and the earlier prefix is independent of the later mark. This also shows that all mixed derivatives of gauge functions below use their ordinary fixed-axis two-link Hessians. A choice of the first side as base gives the construction directly; any loop base with all selected links occurring once in the stated orientation gives the same formula.

Let $\chi_e$ be a smooth product of invariant cutoffs of the at most six incident plaquette squared chords. It equals one when all chords are at most a fixed fraction of the admissibility threshold and vanishes before any incident hard boundary. It satisfies $0\le\chi_e\le1$, $|V_e\chi_e|\le C$, and $V_f\chi_e=0$ for $e\ne f$. The actual physical [one-plaquette estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/plaquette_distribution.md) gives $\mathbb E(1-\chi_e)\le C_Kg^2$. On the open full-probability invertible set write $\rho=e^{-S_g/g^2}\mathcal W(L)p$, where $p=\operatorname{Pf}(CD)/\operatorname{Pf}(2C)$ and $D=2I-4B L^{-1}B^\dagger$ is the original site operator. Put
$$
 H_e=V_e\chi_e+\chi_e V_e\log\rho .
$$
For any smooth test $\varphi(W,U_{\rm ext})$, product Haar integration by parts gives $\mathbb E[\chi_e V_e\varphi]=-\mathbb E[H_e\varphi]$. For distinct marks it gives the exact cross identity
$$
                  \mathbb E H_eH_f
 =-\mathbb E[\chi_e\chi_f V_eV_f\log\rho].                    \tag{2}
$$
Indeed $V_e(V_f\chi_f)=0$ and $V_e\chi_f=0$. At fixed $N$ both identities pass through the Pfaffian zeros by first using the strictly positive smooth factor $p+u$, $u>0$, in place of $p$. Near an incident hard face the corresponding cutoff and its derivatives vanish. At every other hard face the two differentiated directions are tangent. For the limit in these integrations, $|V_e p|^2\le C_N p$ wherever the cutoff is nonzero: along a local link arc a nonnegative smooth function with bounded second derivative has this bound by optimizing its quadratic Taylor lower estimate, with a finite constant also where the maximizing arc reaches a fixed chart edge. Fixed finite-volume charts with slightly enlarged admissibility margin give these local derivative bounds. Thus all weighted products of logarithmic derivatives are dominated at this fixed cutoff. At a zero set of positive measure the first and second derivatives of the analytic site Pfaffian vanish almost everywhere (in a chart it either vanishes identically or its zero set has measure zero). This proves (2) with the original weight and no mass perturbation in the resulting inequality.

**Local bounds for the site and heat factors.** Put $G=D^{-1}$ on this invertible set and let $M_e$ be the diagonal site multiplier $e^{-\alpha d(x,e)}$ for a fixed sufficiently small positive $\alpha$. In unit directions the cell map and its links obey
$$
 V_e D=M_e A_e M_e,\qquad
 V_fV_e D=e^{-\alpha d(e,f)}
       (M_e A_{ef}M_f+M_f A'_{ef}M_e),
 \qquad \|A_e\|+\|A_{ef}\|+\|A'_{ef}\|\le C .               \tag{3}
$$
The second bound here is needed only above the fixed mark separation. Differentiate the displayed one-cell formula for $D$. Each differentiated cell map or Dirac multiplier is supported in a bounded neighborhood of its original link (on both arguments for a smoothing kernel), in the local polar identification of the varied bundle. The gapped inverse $L^{-1}$ between any two unit cells costs $Ce^{-c d}$ by exponential conjugation. In two separated derivatives there is no local factor depending on both links. Every resulting product follows either the ordered chain $x,e,f,y$ or $x,f,e,y$, with a bounded number of convolutions through bounded-size anchors. In one derivative the chain is $x,e,y$. Absorb part of each exponential into the factors in (3); the remaining endpoint exponentials give bounded row and column sums. This proves (3) with uniform constants also for the color axes determined by the prefixes. The [gapped two-link calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/gluino_gauge_response.md) gives $|V_eV_f\log\mathcal W(L)|\le Ce^{-c d(e,f)}$ at this separation. The gauge second derivative has the same distance bound before its factor $g^{-2}$, by [the native transport kernels](sparse_native_holonomy_comparison.md). Its single derivative is bounded by $C$ in unit-coupling units.

For clarity the one-link heat force itself satisfies $|V_e\log\mathcal W(L)|\le C$ on real fine-admissible fields. Here is a local proper-time justification. Write $K_1=L^\dagger L=K_0+R$, with $K_0=\not D_f^\dagger\not D_f$ differential and $R$ the uniformly smoothing finite-range lift. In the local polar identification $K_0'$ is a differential operator of order at most one supported in a fixed number of cells, and $R'$ has uniformly bounded trace norm and support in a fixed enlargement. A prime here is the one-link variation. For $0<t\le1$ the differentiated heat trace is $-t\operatorname{Tr}[(K_0'+R')e^{-tK_1}]$. The $R'$ term costs $Ct$. Replacing $e^{-tK_1}$ by $e^{-tK_0}$ in the first term costs at most $Ct^2$: in the Duhamel integral $K_0'e^{-uK_1}R$ has bounded trace norm, uniformly in $0\le u\le1$, by the graph-norm smoothing bound into every fixed local Sobolev order and the support of its output. The remaining semigroup is a contraction. These localized trace and graph bounds are established in [the heat comparison, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/local_sector_comparison.md). For the remaining differential trace use the differentiated diagonal of the local heat parametrix to order greater than four on that fixed support, applying $K_0'$ in its first variable before taking the diagonal. Bounded geometry and the fixed support give a remainder $O(t)$ for $-t\operatorname{Tr}(K_0'e^{-tK_0})$ after the divergent and constant coefficients. These coefficients equal the derivatives of the original integrated heat coefficients by uniqueness of the small-time expansion (at each fixed volume the differentiated parametrix is uniform in a small parameter arc). For $t\ge1$, $K_0'e^{-tK_1}$ has trace norm $C e^{-c t}$ by the same local Sobolev embedding, elliptic graph estimates and the gapped spectrum; $R'$ already has bounded trace norm. Integration against $dt/(4t)$ proves the uniform one-link force.

**Second moment of the total divergence.** At an invertible point $V_e\log p=\tfrac12\operatorname{Tr}(G V_eD)$ by the Pfaffian determinant identity. Equations (3), $\|M_e\|_{\rm HS}\le C$, and the bounds just given imply
$$
             \mathbb E H_e^2
      \le C(1+g^{-4})+C\mathbb E\|M_eG\|_{\rm HS}^2 .
$$
The mixed derivative has the two traces $\tfrac12\operatorname{Tr}(G V_fV_eD-GV_fD\,G V_eD)$. The first is bounded by $Ce^{-\alpha d(e,f)}(\|M_eG\|_{\rm HS}+\|M_fG\|_{\rm HS})$, using the bounded local Hilbert--Schmidt norm of the remaining weight and normality of $G$ if the adjoint occurs. The second is bounded by $C\|M_e G M_f\|_{\rm HS}\|M_f G M_e\|_{\rm HS}$. On summing over $f$, the inequality $2xy\le x^2+y^2$ and $\sum_f M_f^2\le C I$ give a bound by $C(\|M_eG\|_{\rm HS}^2+\|GM_e\|_{\rm HS}^2)$. The translation-invariant actual vacuum satisfies
$$
 \mathbb E\|M_eG\|_{\rm HS}^2+\mathbb E\|G M_e\|_{\rm HS}^2
       \le (C/V)\mathbb E\|G\|_{\rm HS}^2 .
$$
This uses the site sum of the diagonal against the fixed exponential weight and permits arbitrary field-dependent color prefixes. Combining (2) with the preceding absolute trace bounds, and summing the gauge and gapped exponential responses, gives
$$
 \mathbb E\left|n^{-1}\sum_e H_e\right|^2
  \le \frac{C}{n}\left(1+g^{-4}+V^{-1}\mathbb E\|D^{-1}\|_{\rm HS}^2\right).  \tag{4}
$$
All inverse moments on the right are finite at each fixed cutoff by quartet saturation. For a site quartet with singular value $s<2$ the mixed uniform mass coefficient is $a^2(s^{-2}-1/4)$ relative to the invertible vacuum. The other site singular values at $s=2$ carry no mass coefficient after contact subtraction. The normal site matrix has $12V$ complex rows, so at the invertible point $\|G\|_{\rm HS}^2=3V+4\sum_{\rm quartets}(s^{-2}-1/4)$. The full $H_N$ also includes nonnegative normalized singular contributions. Hence
$$
 V^{-1}\mathbb E\|D^{-1}\|_{\rm HS}^2\le 3+4H_N/(a^2 V)
                            =3+4H_N/(\ell^2 N^2).                    \tag{5}
$$

**Joint total variation.** For any $h\in SU(2)$ write $h=\exp(tT)$ with $|t|$ bounded by the group diameter. For a bounded smooth joint test $f$ with $\|f\|_\infty\le1$ integrate $f(\exp(sT)W,U_{\rm ext})$ from $s=0$ to $s=t$ and call the result $\varphi$. Its sup norm is at most $|t|$; each $V_e\varphi$ equals $f(hW,U_{\rm ext})-f(W,U_{\rm ext})$. Average the integration-by-parts relation over marks, use $\mathbb E(1-n^{-1}\sum_e\chi_e)\le C_Kg^2$, and apply Cauchy--Schwarz to (4). This bounds the absolute expected difference by the right side of (1), uniformly in $h$ and $f$. Integrate $h$ against Haar. Smooth tests yield the same variation bound as measurable tests by approximation against the two finite Borel probabilities on the compact product group. The remaining physical input for convergence in (1) is the stated upper bound on one original site susceptibility on the actual logarithmic trajectory.

**Sharper criterion in physical probability.** Put $\Xi=V^{-1}\|D^{-1}\|_{\rm HS}^2$ on the invertible set. For every threshold $s\ge1$ one has the additional bound
$$
 d_{\rm TV}\big(\mathcal L(W,U_{\rm ext}),
     {\rm Haar}\otimes\mathcal L(U_{\rm ext})\big)
 \le C_K g^2+C\Pr(\Xi>s)+C\sqrt{(1+g^{-4}+s)/n}.                \tag{6}
$$
Thus $\Xi/N\to0$ in probability suffices, regardless of the contribution of rare events to its mean. Failure of joint Haar convergence forces a subsequence and a constant $c>0$ with $\Pr(\Xi>cN)>c$ on that subsequence, after reducing $c$.

Choose a fixed smooth function $0\le u\le1$ on the real line equal to one through $1$ and zero from $2$ onwards. Write $v=u(\Xi/s)$ and set $v=0$ on singular fields. At fixed volume this vanishes on an open neighborhood of all singular fields since the least site singular value there is zero. Put $X=n^{-1}\sum_e\chi_e V_e$, $S=n^{-1}\sum_e H_e$, and
$$
 A_e=\|GM_e\|_{\rm HS}^2+\|M_eG\|_{\rm HS}^2 .
$$
Differentiating $\Xi$ with $V_eG=-G(V_eD)G$ gives
$$
 |V_e\Xi|\le C V^{-1}\|G\| A_e\le C\sqrt{\Xi/V}\, A_e .
$$
Indeed cyclically place the two exponential endpoint weights around $G G^\dagger G$ in its trace against the bounded middle factor of (3), and use Hilbert--Schmidt Hölder on the outer two legs. The fixed spatial weights give $\sum_e A_e\le C V\Xi$. Translation invariance with the invariant event $\Xi\le2s$ gives $\mathbb E[\mathbf1_{\Xi\le2s}A_e]\le Cs$. Consequently
$$
 \begin{aligned}
 \mathbb E|Xv|^2
 &\le \frac{C}{Vs}\mathbb E\left[\mathbf1_{\Xi\le2s}
               \left(n^{-1}\sum_e A_e\right)^2\right]\le Cs/n,\\
 \mathbb E|V_e v|^2&\le Cs.
 \end{aligned}                                                       \tag{7}
$$
For the first inequality on the right use $n^{-1}\sum_eA_e\le CVs/n$ on the event and its restricted mean $Cs$. For the second use $A_e\le CVs$ and the same restricted mean.

Write $I=\mathbb E[v^2 S^2]$. In summing (2) with insertion $v^2$, the diagonal sum of $v^2 H_e^2$ divided by $n^2$ costs at most $C(1+g^{-4}+s)/n$ by the original diagonal estimate and translation invariance with $\Xi\le2s$. The separated Hessians times $v^2$ cost the same bound using the restricted mean of $A_e$. Integration by parts also differentiates $v^2$. Its off-diagonal sum is
$$
 -2\mathbb E[v S Xv]+\frac{2}{n^2}\sum_e\mathbb E[v H_e\chi_e V_e v].
$$
The restored diagonal term has absolute value at most $C(1+g^{-4}+s)/n$ by Cauchy--Schwarz and the second bound of (7). The first term costs at most $2\sqrt{I}\,(Cs/n)^{1/2}$. Solving the quadratic inequality yields $\sqrt I\le C\sqrt{(1+g^{-4}+s)/n}$. For the bounded $\varphi$ of the group translation argument, integration by parts now reads $\mathbb E[v^2X\varphi]=-\mathbb E[(v^2 S+2v Xv)\varphi]$. The mismatch of $v^2 n^{-1}\sum_e\chi_e$ with one has expectation bounded by $\Pr(\Xi>s)+C_Kg^2$. Applying (7) proves (6). If $\Xi/N\to0$ in probability, choose thresholds $s_N=o(N)$ with $\Pr(\Xi>s_N)\to0$ by a diagonal choice. Conversely choose $s=cN$ with $c$ sufficiently small in (6). This proves the stated probability implication using only the original massless integrals.
