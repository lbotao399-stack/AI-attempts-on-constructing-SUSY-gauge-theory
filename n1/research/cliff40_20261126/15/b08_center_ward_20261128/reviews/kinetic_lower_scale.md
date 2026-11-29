# Lower kinetic scale in the complete physical current

Independent scientific review, 29 November 2026. Use the physical mass cap, fitted running, time $t=N/3$, spatial volume $n=N^3$, four propagated columns $W_\alpha$ and spectral bound $H_N=O(n)$ of the [current slice calculation](current_slice_concentration.md). Here $W_\alpha$ denotes the original column transformed with the transfer by its common polar unitary. In the kinetic presentation
$$
 T=K^{1/2}v F_m^{\rm can}K^{1/2},\qquad
 K=\prod_{e\ {\rm spatial\ links}}K_e,\qquad
 C_T=e^{40n}\lambda_0^{3n}.
$$
Here $v$ is spatial Wilson multiplication, $\lambda_0=\int e^{-\beta(1-\operatorname{tr}_{\mathbf2}U/2)}dU$ with probability Haar measure, and $\|F_m^{\rm can}\|\le e^{40n}$. Each spatial link has a gauge-invariant representation label $j_e\in\{0,1,\ldots\}$, with representation dimension $j_e+1$. The one-link transfer eigenvalue is $\lambda_j=2e^{-\beta} I_{j+1}(\beta)/\beta$, where $I_{j+1}$ is the modified Bessel function. Spectral probabilities below are the positive joint law of the commuting $j_e$ in the ordered column state, normalized by $\sum_\alpha\|W_\alpha\|_2^2=nZ_Nc_2(t)$. All labels commute with the vertex gauge action, including the periodic seams.

**Low representations.** For a prescribed bond direction $i$ choose a transverse direction $k$. Partition its bonds into three classes by the coordinate $x_k$ of their beginning modulo three. Each class has $n/3$ members. For each bond in a class, keep the plaquette based at the same $x$ in the $i,k$ plane with positive directions. Its only other direction-$i$ bond begins at $x+\hat k$ and is outside the class. Conditioning on all link coordinates outside any selected subset $A$ of the class therefore makes these plaquette weights independent one-link multiplication factors. Shared *fixed* edges are allowed.

Let $P_A$ require $j_e\le a\sqrt\beta$ on every $e\in A$, where $a>0$ is fixed and will be chosen small. On one bond, the band projection has constant diagonal kernel $R=\sum_{0\le j\le\lfloor a\sqrt\beta\rfloor,\ {\rm irreps}}(j+1)^2$ relative to Haar, by the Peter–Weyl addition formula. Each selected plaquette is a left/right translate or inverse translate of the one-link Wilson weight, of integral $\lambda_0$. Its positive compression to this band has norm bounded by its trace $R\lambda_0$. All other plaquette weights are at most one. In the measurable direct integral over the complementary coordinates, $P_A$ acts only in the selected link variables, and the upper product of one-link factors is a tensor product there. Thus
$$
 \|P_AvP_A\|\le (R\lambda_0)^{|A|}\le(8a^3)^{|A|}
$$
eventually, since $\lambda_0\le\beta^{-3/2}$, $R\le(\lfloor a\sqrt\beta\rfloor+1)^3$ and $a\sqrt\beta\ge1$. These are full kinematic inequalities.

In a class of $k'=n/3$ bonds let $P$ require at least $\rho k'$ low labels for fixed $0<\rho<1$. Its indicator is bounded by the sum of $P_A$ over subsets of size $\lceil\rho k'\rceil$. Since $P$ commutes with $K$, positivity and equality of the two squared factor norms yield
$$
 \|P T P\|\le C_T\|P vP\|
 = C_T\|v^{1/2}P v^{1/2}\|
 \le C_T\,2^{k'}(8a^3)^{\lceil\rho k'\rceil}.
$$
The complete inverse moment at the propagated output is $C_T\sum_\alpha\|T^{-1/2}W_\alpha\|_2^2/(nZ_Nc_2(t))\le e^{H_N}$. Factor $PW_\alpha=(P T^{1/2})(T^{-1/2}W_\alpha)$ on this form domain. For each fixed $D>0$ choose $a$ sufficiently small that $e^{H_N}2^{k'}(8a^3)^{\lceil\rho k'\rceil}\le e^{-(D+1)n}$ eventually. The three directions and three classes partition all $3n$ links. Hence the probability that a fraction at least $\rho$ of *all* links are low is at most $9 e^{-(D+1)n}$. In particular any one spatial link has $\Pr(j_e>a\sqrt\beta)\ge1/3$ at large cutoff by taking $\rho=1/2$ and using translation and cubic symmetry of the four-row sum.

There is an upper band too. Write $h_j=-\log(\lambda_j/\lambda_0)$. The exact Wilson estimate $h_j\ge j^2/[2(\beta+j)]$ implies $h_j\ge A^2/4$ on $j\ge A\sqrt\beta$ once $\beta\ge A^2$. The positive transfer comparison in the kinetic presentation gives $\mathbb E\exp(\sum_{e\,{\rm spatial\ links}}h_{j_e})\le e^{H_N}$. If a fraction $\rho$ of links exceed $A\sqrt\beta$, the exponent is at least $3n\rho A^2/4$. Choose $A$ large to get an upper-tail cost below $e^{-(D+1)n}$. Using $\rho/2$ in each argument proves that for every $0<\rho<1$ and $D>0$ there are $0<a<A<\infty$ for which at least a fraction $1-\rho$ of the physical spatial links have $a\sqrt\beta<j_e<A\sqrt\beta$ with probability at least $1-e^{-Dn}$ eventually. [One-link energy, (10)](../../b08_complete_current_energy_20261128/current/local_haar_current_transport.md)

**All four fundamental transport errors.** For $r_d=I_{d+1}(\beta)/I_d(\beta)$ the positive Bessel integral gives $r_d'>0$ and the recurrence gives $r_d'=1-(2d+1)r_d/\beta-r_d^2$. Therefore
$$
 -\log r_d\ge\operatorname{arsinh}((d+1/2)/\beta).
$$
In input label $j\ge1$ the fundamental multiplier couples to $j+1,j-1$. The absolute log ratios are $-\log r_{j+1}$ for the outward branch and $-\log r_j$ for the inward branch. The opposite orientation obeys the same inequalities. For either ratio or its reciprocal the absolute square-root difference from one is at least $1-e^{-|\log(\lambda_{j\pm1}/\lambda_j)|/2}$. On $j>a\sqrt\beta$ this is at least $a/(4\sqrt{2\beta})$ eventually, since $\operatorname{arsinh}z\ge z/\sqrt2$ for $0\le z\le1$ and $1-e^{-w/2}\ge w/4$ for $0\le w\le1$. Monotonicity permits using this last inequality at $w=\operatorname{arsinh}(a/\sqrt\beta)$ even for arbitrarily large $j$.

For each $U_e$ equal to fundamental link multiplication or its adjoint and each $\sigma=1,-1$, the exact positive product of $K^{\sigma/2}U_e K^{-\sigma/2}-U_e$ with its adjoint on the input has the preceding squared branch differences as eigenvalues. This is a joint functional calculus of commuting Wilson and conjugated Wilson operators, retaining both branches and every magnetic index. On the core and then on the full logarithmic form domain it dominates $[a^2/(32\beta)]\mathbf1_{\{j_e>a\sqrt\beta\}}\otimes I_2$. The established upper form is $(5h_{j_e}/\beta+4/\beta^2)\otimes I_2$. The full fundamental spectator contributes exactly two to the squared column normalization. Thus
$$
 \frac{a^2}{96\beta}\ \le\
 \frac{\sum_{\alpha\ {\rm spinors}}
 \|(K^{\sigma/2}U_e K^{-\sigma/2}-U_e)(W_\alpha\otimes I_2)\|_2^2}
      {2nZ_N c_2(t)}
 \ \le\ \frac{5H_N}{3n\beta}+\frac4{\beta^2}.
$$
The bare one-link multiplier here is in the common kinetic presentation. The four positive products and their domains are the ones in the accepted transport theorem. [Wilson products, (13)–(14)](../../b08_complete_current_energy_20261128/current/local_haar_current_transport.md) · [Bessel ratio derivative][pressure]

**Centered Wilson score.** The commuting one-link stiffness derivative at fixed source has eigenvalue $\partial_\beta\log(\lambda_j/\lambda_0)=\sum_{d=1,\ldots,j;\ {\rm adjacent\ ratios}} r_d'/r_d$. In the probability density $p(t)$ proportional to $e^{\beta t}(1-t^2)^{d-1/2}$, $-1\le t\le1$, one has $r_d=\mathbb E t$, $r_d'=\operatorname{Var}(t)$. For $3\le d\le\beta$, integration by parts gives $\mathbb E[(t-r_d)(\log p)']=-1$ and $\mathbb E[((\log p)')^2]=\mathbb E[-(\log p)'']$, since both $p$ and $p'$ vanish at the endpoints. With $0<r_d<1$, Cauchy–Schwarz and the Bessel integral yield
$$
 \begin{aligned}
 1&\le\operatorname{Var}(t)\,\mathbb E[-(\log p)''],\\
 \mathbb E[-(\log p)'']&\le4d\,\mathbb E[(1-t^2)^{-2}]
 =\frac{4d\,\beta^2 I_{d-2}(\beta)}{(2d-1)(2d-3)I_d(\beta)}
 \le \frac{36\beta^2}{d}.
 \end{aligned}
$$
Indeed $I_{s-1}/I_s=2s/\beta+I_{s+1}/I_s\le1+2s/\beta\le3$ for $s\le d\le\beta$. For $j>a\sqrt\beta$ sum over $3\le d\le\lfloor a\sqrt\beta\rfloor$, with all omitted terms nonnegative. For large $\beta$ this gives $\partial_\beta\log(\lambda_j/\lambda_0)\ge a^2/(576\beta)$. The established form upper is $(4h_j+1)/\beta$, hence
$$
 \frac{a^2}{1728\beta}
 \le \mathbb E_{\rm cut}\!\left[
 K^{-1}\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)I\right]
 \le \frac{4H_N/(3n)+1}{\beta}.
$$
This derivative acts only on bond $e$ of the product $K$. The full ordered Ward derivative also differentiates other factors and its signed normalization. [Centered one-bond form, (14)–(18)](../../b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md)

[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
