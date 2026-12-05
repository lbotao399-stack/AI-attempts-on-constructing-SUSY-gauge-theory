# A uniform high-energy error for the physical terminal insertion

Issue #305, adjoint overlap C14. Input main 8eb6d9e86847620e00443d918b8a268b81560fa4. Li Botao (operator), OpenAI Codex (derivation).

The [terminal top word](fixed_resolution_saturation.md) has undivided density $T_b=c_b^{r/2}\operatorname{Pf}(C[D+tP])$, with the original massless Dirac operator $D$, charge matrix $C$, $r$ terminal coordinates, block width $b=3^j\ge3$, contact $c_b=(1-b^{-1})/2$, coisometry $Q_b$, $P=Q_b^TQ_b$, and $t=1/(bc_b)$. The denominator $Z_0$ is the original untwisted thermal vacuum integral. The November [definition and Ginsparg–Wilson identity, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63) use the safe Hermitian Wilson kernel, ensured on the [plaquette collar](gauge_weight.md). In this normalization $D$ is normal and $\operatorname{Re}D=D^*D$. The star denotes the Hilbert adjoint. The window is in the physical Dirac singular values $|D|=(D^*D)^{1/2}$.

### Uniform comparison on each original field

Fix a dimensionless threshold $M>0$. Take $h(x)=1$ on $[0,M]$, $h(x)=2-x/M$ on $[M,2M]$, and $h(x)=0$ on $[2M,\infty)$. Inside matrix products write $h=h(b|D|)$. The filtered insertion retains the entire fine matrix $D$ in its undivided density. At every admitted configuration,
$$
 (1+1/(Mc_b))^{-r/2} T_b
 \ \le\ c_b^{r/2}\operatorname{Pf}(C[D+t hPh])
 \ \le\ (1+1/(Mc_b))^{r/2} T_b.                                      \tag{1}
$$

Indeed $|D|^2=(D+D^*)/2$ commutes with chirality and with the [antiunitary spin symmetry](spectral_mass.md). Since $D^TC=CD$ and $D^*=\mathrm{chir}\,D\,\mathrm{chir}$, the same charge intertwining holds for $|D|^2$ and by real functional calculus for $h$. Thus $hPh$ is positive semidefinite and has the symmetries required by the [real Pfaffian continuation](fixed_resolution_saturation.md). Add $\epsilon 1$ to $D$ for $\epsilon>0$, holding $h$ fixed. Scaling either perturbation continuously from zero preserves strict accretivity, reality and the positive Pfaffian orientation. By the determinant lemma and the Pfaffian square identity, the ratio of each regularized density to $\operatorname{Pf}(C[D+\epsilon 1])$ is the square root of the absolute determinant of its $r$-dimensional matrix
$$
 c_b1+b^{-1}Q_b(D+\epsilon 1)^{-1}Q_b^T,\qquad
 c_b1+b^{-1}Q_bh^2(D+\epsilon 1)^{-1}Q_b^T,                            \tag{2}
$$
respectively. Both have Hermitian part at least $c_b1$. Normality gives $|z+\epsilon|\ge |z|$ for each eigenvalue $z$ of $D$, since $\operatorname{Re}z\ge0$. The difference of (2) has norm at most $1/M$ because $1-h^2$ vanishes on $b|z|\le M$. The inverse of either matrix has norm at most $1/c_b$. Multiplying either matrix by the inverse of the other therefore has norm at most $1+1/(Mc_b)$. Its absolute determinant is bounded by this number to power $r$. Taking the positive square root and then $\epsilon\downarrow0$ proves (1), including common zeros.

### The original normalization and its plaquette energy

Multiply (1) by the original positive plaquette weight, integrate and divide by $Z_0$. The free thermal neighborhood gives two strictly positive normalized integrals. At every bare coupling the absolute difference of their logarithms is bounded by
$$
 \frac r2\log(1+1/(Mc_b))\ \le\ \frac r2\log(1+3/M).                   \tag{3}
$$
For fixed $r$ the error tends to zero uniformly in every fine cutoff and coupling. An upper bound for the filtered integral divided by $Z_0$ at **one** fixed $M>0$ is necessary and sufficient for the fixed-resolution [full-source criterion](terminal_normalization_equivalence.md). On the unit torus $N=32b$ the insertion uses only Dirac modes with $N|z|<64M$. The gauge weight, all fine vacuum factors and block transports are retained.

With expectations taken under the original and filtered top-word densities, each divided by its own integral, differentiation as in [the plaquette-energy identity](terminal_plaquette_energy.md) gives, for $0\le\beta_1\le\beta_2<\infty$,
$$
 \left|\int_{\beta_1}^{\beta_2}
       \left(\langle S_W/4\rangle_{\mathrm{top},\beta}
            -\langle S_W/4\rangle_{\mathrm{filtered},\beta}\right)d\beta\right|
 \le r\log(1+3/M).                                                     \tag{4}
$$
Here $S_W/4$ is the sum of the original plaquette deficits. The integral equals the change of a log ratio up to sign and (3) bounds both endpoints. The continuous filter permits the fixed-$N$ central residue limit of [the unfiltered calculation](terminal_plaquette_energy.md), since both amplitudes are continuous on the collar and positive at the central orbits. Thus (4) includes $\beta_1=4\log N/K_0$ on the [Ward family](ward_mass_calibrated_domains.md) and $\beta_2=\infty$.

### Exact contribution from vacuum-null fields

At one field let $d=\dim\ker D$, let $\Pi_0$ be its orthogonal kernel projection and let $H=Q_b\ker D$ be its image in the terminal space. Let $D^+$ denote the inverse on $(\ker D)^\perp$ extended by zero on $\ker D$. If $\dim H<d$, a nonzero zero mode belongs to $\ker Q_b$. Both top-word densities then vanish. If $\dim H=d$, the filtered density is exactly
$$
 \left(\prod_{\substack{\sigma>0\\\mathrm{singular\ values\ of}\ D}}
               \sigma^{1/2}\right)b^{-d/2}
 \det\nolimits_H(Q_b\Pi_0 Q_b^T)^{1/2}
 \left|\det\nolimits_{H^\perp}\!\left(
   c_b1+b^{-1}Q_b h^2 D^+ Q_b^T\right)\right|^{1/2}.                  \tag{5}
$$
The product counts multiplicities. A determinant with subspace subscript is that of the orthogonal compression. The determinant on the zero space is one. The same formula with $h=1$ gives $T_b$.

To verify (5), the positive regularized vacuum divided by $\epsilon^{d/2}$ tends to the product in (5) by normality and the determinant square identity. In the filtered matrix (2), the pole is $b^{-1}\epsilon^{-1}Q_b\Pi_0 Q_b^T$ since $h(0)=1$. It is positive definite on $H$ and zero on $H^\perp$. Multiply the rows belonging to $H$ by $\epsilon$ and take the limit in a basis adapted to $H\oplus H^\perp$. The upper right block vanishes, the upper left tends to $b^{-1}Q_b\Pi_0 Q_b^T|_H$, and the lower right tends to the compression in (5). This cancels every power of $\epsilon$ when $\dim H=d$.

The remaining estimate is a uniform upper bound for the integral of (5) divided by $Z_0$ on the massless Ward family, including $d=0$ and every detected $0<d\le r$. Equation (4) pays the complementary high-mode contribution to the signed energy integral. C14 requires control of the low-energy integral.
