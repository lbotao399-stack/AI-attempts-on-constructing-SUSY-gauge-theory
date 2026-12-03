# A positive-mass comparison on prescribed events at negative sea mass

Li Botao with OpenAI Codex. Wilson–Majorana B08/C14, [Issue 15][issue]. Retain the [November one-flavor Wilson stencil and adjoint Majorana orientation][november], the original fundamental Wilson action, periodic spatial gluinos and the antiperiodic temporal seam. Set $V=N^4$, $3\mid N$, $\beta=4\log N$. Fix $A>0$, let $\delta=A/\beta$ and take $N$ sufficiently large for both masses $\pm\delta$ to lie in the bare cap. Denote the original signed thermal partitions by $Z_{\pm\delta}$ and the positive-mass probability by $\nu_+$. In the negative-mass Dirac matrix count each singular value once per skew pair of its charge form. At $t=\delta e^{-1/2}$ the product $H_t$ replaces every such magnitude smaller than $t$ by $t$. For every measurable set of gauge fields $B$, with probability Haar measure $dU$ and total Wilson plaquette deficit $E$,

$$
 \frac{1}{Z_{-\delta}}\int_B H_t e^{-\beta E}dU
 \le \exp\!\left[C_A V\beta^{-3/2}(1+\log\beta)\right]\nu_+(B)+e^{-V/2}. \tag{1}
$$

The pointwise maximum over source degrees and orthonormal frames is inside this integral. The [existing scalar and comass theorem, equations (1) and (4)][scalar], already bounds the unconditional integral at each subextensive degree. Equation (1) retains the event under the positive-mass probability at the indicated threshold.

## Removing a pair and changing the mass

Write $D_0$ for the massless Wilson matrix and $W=(D_0+D_0^\dagger)/2$ for its positive covariant Wilson term. With $D_\pm=D_0\pm\delta I$, $L=D_+^\dagger D_+$ and $X=L^{-1/2} W L^{-1/2}$,

$$
 L^{-1/2}D_-^\dagger D_- L^{-1/2}=I-4\delta X,\qquad
 0\le4\delta X\le I,\qquad L\ge\delta^2 I .
$$

Let $F_j$ be the product of the largest $6V-j$ paired singular values at negative mass. It bounds every undivided $2j$-row Majorana insertion with orthonormal rows, including on a singular field. The [skew-pair cofactor bound][endpoint] implies $H_t=\max_{0\le j\le6V}t^jF_j$. Apply exterior-power submultiplicativity in degree $12V-2j$ to $D_-^\dagger D_-=L^{1/2}(I-4\delta X)L^{1/2}$ and take the fourth root. The $L$ factor is bounded by $p_+\delta^{-j}$, where $p_+$ is the original positive oriented Pfaffian. For $I-4\delta X$ discard the smallest $2j$ eigenvalues. The omitted eigenvalues of $4\delta X$ each cost at most one in the trace, and $1-u\le e^{-u}$ on $[0,1]$. Hence

$$
 F_j\le p_+\delta^{-j}\exp(-\delta\operatorname{Tr}X+j/2),
 \qquad H_t\le p_+\exp(-\delta\operatorname{Tr}X).                  \tag{2}
$$

## Lower bound on the trace in the original gauge field

Write $B_U$ for the stack of the four covariant forward differences divided by $\sqrt2$, so $B_U^\dagger B_U=W$. In this section the subscript $I$ means identity gauge links with the same seam. For any matrix $Y$ mapping oriented-link rows back to site rows, completing a Hilbert–Schmidt square gives

$$
 \operatorname{Tr}X\ge 2\operatorname{Re}\operatorname{Tr}(B_UY)
                         -\|D_+Y\|_{\rm HS}^2 .                      \tag{3}
$$

At the flat field equality holds for $Y=L_I^{-1}B_I^\dagger$. For the source link leaving $x$ in direction $\mu$, use this flat trial column in the frame parallel transported along the coordinate-ordered shortest paths rooted at $x$. Transform its site outputs and its source fiber back to the original frame. Different columns may be chosen independently in (3). The two sites of the source link have identity adjoint transport in its frame. Thus the linear term, traced over the source spin and color, equals its flat value, also across the common spin seam.

In that frame let $R$ be the adjoint link matrix at a given displacement $z$ from $x$, and let $d(z,0)$ be periodic graph distance. For fields with $E/V\le C_0/\beta$, the [rooted-path estimate, equation (2)][frame] bounds the average of $\|R-I\|_{\rm HS}^2$ over $x$ by $C(1+d(z,0))^2/\beta$. Away from a centered-coordinate cut this follows by interchanging at most $d(z,0)$ path steps and averaging the squared plaquette chords. At the cut use the uniform matrix bound and $d(z,0)\ge N/2-1$. This also covers flat fields with nontrivial holonomy.

For a fixed source orientation, the flat trial has Fourier multiplier given by the conjugate forward-difference symbol divided by the squared free singular value $L_I(p)$. If $p$ is a thermal lattice momentum, $W(p)$ is the sum of $1-\cos p_\mu$ over the four axes, and $L_0(p)$ is the massless free squared singular value, then

$$
 L_I(p)=L_0(p)+2\delta W(p)+\delta^2,\qquad
 L_0(p)=2W(p)+2\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}
                    (1-\cos p_\mu)(1-\cos p_\nu).
$$

For either the trial multiplier or its product on the left by the flat $D_+(p)$, its norm is bounded by $C/(\delta+|p|)$ and its first momentum derivatives by $C/(\delta+|p|)^2$, using periodic distance to zero. Indeed $L_I(p)\ge c(\delta+|p|)^2$, its first derivatives are bounded by $C|p|$, and the forward-difference numerator vanishes linearly. The flat Dirac matrix and its derivatives are uniformly bounded. Here $\delta\ge1/N$ eventually. Finite Fourier Parseval applied to adjacent momentum differences in each direction, as in [the weighted kernel proof, equation (3)][frame], bounds the sum over displacements of $(1+d(z,0))^2$ times the squared norm of either kernel by $C(1+|\log\delta|)$. The squared difference quotient costs the thermal-grid average of $(\delta+|p|)^{-4}$, bounded by summing four-dimensional shells. The temporal half-grid shift preserves Parseval and each grid permutation.

Expand the squared term in (3) about the flat operator separately in each source frame. The square of the changed hops is at most eight times the sum of their squares. The mixed term with one changed hop has, after summing over the three source colors, the factor
$\operatorname{tr}_{\bf3}(R-I)=-\|R-I\|_{\rm HS}^2/2$. This identity also holds for a reverse hop. The remaining spin factors contain the flat trial and its flat Dirac image, at displacements differing by at most one. Bound their product by half the sum of the squared norms. The rooted-path estimate and the two weighted kernel bounds now give

$$
 V^{-1}\operatorname{Tr}X\ge
 V^{-1}\operatorname{Tr}(L_I^{-1}W_I)-C\beta^{-1}(1+|\log\delta|).
                                                                    \tag{4}
$$

Let $F'(0)$ be the [bare free scalar tangent][scalar], six times the normalized Brillouin-zone integral of $W(p)/L_0(p)$. The normalized thermal-grid average of $1/W(p)$ is bounded uniformly by four-dimensional shell counting and the temporal half shift. Since $L_I,L_0\ge2W$, the change of the averaged ratio $W/L$ on adding $\delta$ is bounded by $C(\delta+\delta^2)$. The function $W/L_0$ extends to $1/2$ at the origin and is Lipschitz: the sum of the pair products in $L_0$ divided by $W$ has gradient bounded by $C|p|$ there. The grid error is at most $C/N$. With twelve spin/color entries per momentum, (4) gives
$V^{-1}\operatorname{Tr}X\ge 2F'(0)-C_A\beta^{-1}(1+\log\beta)$.

## Original signed normalization and the Ward determinant

Equation (1) of the [finite signed scalar theorem][scalar] applies on the entire segment $[-\delta,\delta]$ to the bare mass derivative. Integrating gives

$$
 \left|\log(Z_{+\delta}/Z_{-\delta})-2\delta V F'(0)\right|
 \le C_A V\beta^{-3/2}(1+\log\beta).
$$

For the exceptional fields choose $C_0$ independent of $N$. Halving the stiffness costs at most $e^{CV}$ in the positive-mass measure: use $p_+\le 9^{6V}$, the signed partition floor $Z_{+\delta}\ge e^{-CV}Z_{\rm g}$ and the pure partition ratio in [the energy estimate][endpoint]. Thus $\nu_+(E>C_0V/\beta)\le e^{-V}$ for sufficiently large $C_0$. Apply (2) and (4) on the complement. On the exceptional fields use $H_t\le p_+$ and $\log(Z_{+\delta}/Z_{-\delta})\le C_A V/\beta$. This proves (1). At $B$ equal to the entire configuration space the left side is at least one by the triangle inequality and the positivity of $Z_{-\delta}$.

For $-1\le c<1$ let the removed event consist of at least $k$ faces of half-trace at most $c$ in some orientation. Let $P$ and $P_{<k}$ be the full and retained two-history Ward determinants in the original signed units of [the negative-mass calculation][bulk]. For any fixed $0<\lambda<1$ the positive-mass estimate there gives

$$
 \nu_+(B)\le 6 e^{R_N}\binom Vk
   [\lambda^{-3/2}e^{-(1-c)(1-\lambda)\beta}]^k ,
$$

where the spin-seam cost $R_N$ tends to zero for $\delta=A/\beta$. Each marked component on the removed event costs at most $2304N^3/t$ times (1). For $k=\lceil LV/\beta^2\rceil$, $L>0$, the logarithm of the binomial factor is bounded by $k\log(eV/k)$, and $V\beta^{-3/2}(1+\log\beta)=o(V/\beta)$. Bound the unrestricted second factor with (1) on the whole space, then take $N\to\infty$ before $\lambda\downarrow0$. This proves

$$
 \limsup_{\substack{N\to\infty\\3\mid N}}
      \frac{\beta}{V}\log|P-P_{<k}|\le -L(1-c) .
$$

At the smaller threshold $k=\lceil LV\beta^{-5/2}(1+\log\beta)\rceil$ the binomial logarithm is still $o(\beta k)$. Taking $L$ sufficiently large depending on $A,c$ absorbs both positive comparison costs in the product of the two integrals. The error is then at most $\exp[-c_{A,c}V\beta^{-3/2}(1+\log\beta)]$ for some $c_{A,c}>0$. The sign of the retained determinant involves configurations with both signs even when every plaquette passes the smooth cutoff.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[november]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/november_qcd_source_review.md
[endpoint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pfaffian_pressure.md
[scalar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_integrated_sea_zeros.md
[frame]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_anchored_normalization.md
[bulk]: negative_mass_bulk.md
