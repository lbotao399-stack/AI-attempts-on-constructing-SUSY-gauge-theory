# Opposite Ward signs on resolved transfer energies

Issue 149, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex calculation on `0f9f422`. Use $m=-12/(25\beta)$, $g^2=4/\beta=K_0/\log N$, $3\mid N$, and the original thermal partition $Z_N$. At the physical cut $t=N/3$, there are two disjoint positive-energy intervals, of width at most $\eta/N$ each, on which the original spin-projected fit has a **negative numerator and positive determinant**. A second pair gives a positive numerator and positive determinant. Here $\eta>0$ is independent of $N$. Each pair specifies a single filter for every original row and both histories, with one interval for the plus spin and the other for the minus spin. The unrestricted lower endpoint in B08.3.3 still requires the contributions from the rest of the spectrum and the declared mass.

**Ordered spin readings.** At separation $u$, write $p_\sigma$ for the full-source square in spin $\sigma=\pm1$, $a_\sigma=-\partial p_\sigma$ for its negative centered difference, and $z_\sigma=-\partial\operatorname{Re}G_{\sigma,EF}$ for the electric–full pairing with $F=E+B$. Write $P,\widehat\delta$ for the original numerator and determinant. With the same spin filters inserted throughout the [original row algebra](ward_polarization_projection.md),
$$
 P/(2Z_N^2)=a_+z_--z_+a_-,\qquad
 \widehat\delta/(2Z_N^2)=p_+z_-+z_+p_- .
 \tag{1}
$$
A time increment weights a transition of signed energy $x$ by $e^{-x}$, hence $-\partial$ inserts $\sinh x$. We use $x$ for the plus-spin energy and $y$ for the minus-spin energy in (1).

At any fixed integer $u\ge5$, the [all-period two-plane theorem][allperiod] gives the free massless Wilson–Maxwell limit of each original $G_\sigma(u)/g^2$. Its [spectral moment argument][spectrum] gives weak convergence of the positive matrix measures at that lag. Indeed the opposite-lag bound excludes energy below any fixed negative threshold in the limit. The moments of $e^{-\max(x,0)}$ determine the limit on $[0,1]$, whose free support is at finite nonnegative energies. Apply this at $u-1,u,u+1$ separately: the exact difference of the two neighbor measures gives the derivative measure. Polarization and independence then give convergence of products. Their total variations are dominated by products of positive trace measures at these three lags. This also allows sharp frequency boundaries of zero limiting trace measure. The free gluino energy and photon energy have nonconstant real-analytic sum off zero in the spatial Brillouin torus and vanish together only at zero. Their angular-polarization weights are integrable, so each level has measure zero. The same holds for the sum of two independent energies.

Use the notation of the [free pole trace][pole] before its energy integration. At a given momentum and polarization $A,B_{\rm mag},C$ are the electric, magnetic and mixed weights; $w/\sinh E_{\rm f}$ is the spin-dependent massless Wilson pole coefficient. The nonnegative weights $U,V,J,H$ there are
$$
 U=A+B_{\rm mag}+2C,\quad V=A-B_{\rm mag},\quad
 J=\frac w{\sinh E_{\rm f}}(A+B_{\rm mag}),\quad
 H=\frac w{\sinh E_{\rm f}}(A-B_{\rm mag}).
$$
The full-square weight is $U-\sigma H$, and the electric–magnetic difference is $V-\sigma J$. The pole gives $A\ge B_{\rm mag}\ge0$, $C\ge0$ and $0\le w/\sinh E_{\rm f}\le1$. For a symmetric selection of the two energies the symmetrized kernel for $P/(Z_N^2 g^4)$ at the limiting measure is
$$
 \sinh x\sinh y\,[U_xJ_y+U_yJ_x-V_xH_y-V_yH_x]\ge0 .
 \tag{2}
$$
Indeed $U\ge V\ge0$, $J\ge H\ge0$. The common positive pole and time weights are understood. The two terms in the determinant in (1) are individually nonnegative since the electric–full weight is $A(1-\sigma w/\sinh E_{\rm f})+C$. Thus both limiting sum-energy measures are positive. They have strictly positive density on a low-energy interval. In particular for any fixed $k\ge0$, the alternating $k$th forward difference of either unrestricted product at fixed $u\ge5$ is eventually strictly positive, since it multiplies the limiting integrand by $(1-e^{-x-y})^k$.

**Threshold coefficients.** In the following formulas $U(x),V(x),J(x),H(x)$ include angular integration, the radial Jacobian and the pole residues at energy $x$. Use $r$ for the spatial momentum radius. The pole has $x=2r+O(r^3)$ with radial derivative $2+O(r^2)$ uniformly in direction. The leading polarization weights are equal and rotationally invariant after summing the two transverse states. For unit direction $n$ the factor $w/\sinh E_{\rm f}$ is $r^3(1+\sum_{i\;\mathrm{spatial\ coordinates}}n_i^4)/8+O(r^5)$. The sphere mean of the sum is $3/5$. The [rotated plane calculation][pole] gives the electric–magnetic difference divided by the full square at spin-independent leading order as $r^2(1+\sum_{i\;\mathrm{spatial\ coordinates}} n_i^4)/16$. Therefore for the positive leading density coefficient $a$,
$$
 U(x)=a x^3(1+O(x)),\quad V(x)/U(x)=x^2/40+O(x^3),\quad
 J(x)/U(x)=x^3/80+O(x^4),\quad H(x)/U(x)=O(x^5).
 \tag{3}
$$
The same calculation gives an $O(x^4)$ upper bound for the square of the source $E-F/2$ divided by the full square on each angularly integrated shell. This follows from the $O(r^4)$ relative weight of $E-B$ in the rotated plane trace.

On the triangle $x,y>0$, $x+y\le h$, the leading densities in $P/(Z_N^2g^4)$ and $\widehat\delta/(Z_N^2g^4)$ are respectively $a^2 x^4y^4(x^3+y^3)/80$ and $a^2 x^3y^3(x+y)$. The common fixed-lag weight $e^{-u(x+y)}$ tends uniformly to one there. Using $\int_{x+y\le1,\ x,y\ge0}x^i y^j dxdy=i!j!/(i+j+2)!$, the ratio for this selection satisfies
$$
 \lim_{h\downarrow0}\lim_{N\to\infty}
 \frac{P_{x+y\le h}}{h^4\widehat\delta_{x+y\le h}}
 =\frac{2\,7!4!/(80\,13!)}{2\,4!3!/9!}=\frac7{11440}.
 \tag{4}
$$
Here the finite-cutoff selection is $0<x+y\le h$. Keeping the two spin labels ordered instead gives the leading ratio of the densities at comparable $x,y$ as $xy(y-x)/40+O((x+y)^4)$. In particular on $3h\le x\le4h$, $h\le y\le2h$, integration gives $\lim_{h\downarrow0}\lim_{N\to\infty} P/(h^3\widehat\delta)=-8523/29995$. Interchanging the two bands reverses this coefficient. Both denominators are strictly positive after division by $g^4Z_N^2$ at fixed small $h$ and sufficiently large $N$.

**Intervals at the physical separation.** Fix the reference gap $u=5$. On either positive band use the full spectral square multiplied by $\sinh x$ at this reference gap as a positive measure. Its total mass is $a_\sigma(u)$ restricted to the band. Its electric–full pairing has a real density $q$ relative to this measure. The spectral Cauchy–Schwarz inequality bounds the integral of $(q-1/2)^2$ by the derivative-weighted square of $E-F/2$: diagonalize the positive $2\times2$ measure relative to its trace and apply the scalar $2\times2$ minor inequality almost everywhere. Any part of the residual source singular to the full square only increases the upper bound.

Normalize the derivative-weighted full mass on one band to probability. For sufficiently small fixed $h$, then all sufficiently large $N$, the preceding convergence and (3) give
$$
 \begin{aligned}
 &\mathbb E(q-1/2)\ge (17/2)h^2/80 &&\text{on }[3h,4h],\\
 &\mathbb E(q-1/2)\le (9/2)h^2/80 &&\text{on }[h,2h],\\
 &\mathbb E[(q-1/2)^2]\le C^2 h^4,\qquad
 a_\sigma(u)\ge c g^2 h^5 &&\text{on either band}.
 \end{aligned}
$$
Indeed the limiting $q-1/2$ equals $(V-\sigma J)/(2(U-\sigma H))=x^2/80+O(x^3)$. All constants work for either spin. Partition each band into equal half-open intervals of width at most $\eta/N$, including its last endpoint. On any nonzero interval the tilted mean of $q$ at $t=N/3$ is $z_\sigma(t)/a_\sigma(t)$ there. Its density relative to the reference conditional probability is proportional to $e^{-(t-u)x}$ and lies in $[e^{-\eta},e^\eta]$. Averaging the tilted interval means with the **reference** interval probabilities changes their total mean by at most $(e^\eta-1)Ch^2$. Their squared deviations from $1/2$ have mean at most $e^\eta C^2 h^4$ by Jensen. Choose $\eta>0$ so the first error is at most $h^2/160$.

On the high band the mean deviation is now at least $8h^2/80$; on the low band it is at most $5h^2/80$. Discard interval means with deviation of modulus greater than $1/4$. Their absolute first moment costs at most $4e^\eta C^2h^4$. Thus the positive part above $7h^2/80$ on the remaining high band, and the positive part below $6h^2/80$ on the remaining low band, each has integral at least $c h^2$ for small $h$. Cauchy–Schwarz and the same second-moment bound give at least a fixed positive reference probability of good intervals on each band. Choose equal intervals using $\lceil hN/\eta\rceil$ cells per band. Some good interval in each carries reference derivative mass at least $c g^2 h^4/N$ when $Nh\ge1$.

Take the good high interval in plus spin and the good low interval in minus spin, and apply this common spin filter independently in both raw source histories. In (1) the resulting $q_+=z_+/a_+$ is at least $1/2+7h^2/80$ and $q_-=z_-/a_-$ at most $1/2+6h^2/80$. Both belong to $[1/4,3/4]$. Since $\sinh h\le a_\sigma/p_\sigma\le\sinh(4h)$,
$$
 \frac{P}{\widehat\delta}
 =\frac{q_--q_+}{q_-p_+/a_++q_+p_-/a_-}
 \le-\frac{h^2\sinh h}{120}.
 \tag{5}
$$
The selected masses at $t$ are at least their reference masses times $e^{-4h(t-u)}$ and $e^{-2h(t-u)}$, respectively. Hence
$$
 \frac{-P}{Z_N^2g^4}\ge\frac{c h^{10}}{N^2}e^{-6ht},\qquad
 \frac{\widehat\delta}{Z_N^2g^4}\ge\frac{c h^7}{N^2}e^{-6ht}.
$$
Choosing the good low interval in plus spin and high interval in minus spin gives the positive counterpart of (5) with the same absolute bounds. A common $h_N\downarrow0$ can be chosen sufficiently slowly by diagonalizing the finite-cutoff thresholds at each fixed $h$, with $h_N\ge N^{-1/2}$. The displayed lower bounds then have logarithms divided by $N$ tending to zero. These paired spin filters isolate contributions of both signs at the prescribed time. The acceptance criterion uses every spectral component in (1).

[Exact coefficient replay](check_two_history_frequency_sign.py) · [Independent fixed-gap review](two_history_frequency_sign_review.md) · [Independent physical-cut review](physical_frequency_boxes_review.md)

[allperiod]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
[spectrum]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
[pole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
