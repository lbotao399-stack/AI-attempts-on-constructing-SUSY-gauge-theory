# The direct vector tadpole at zero loop momentum

Fix the simple-group color $b$ and let $B$ be its source basis matrix. The two background waves in link direction $1$ have momenta $\pm t e_0$, amplitudes $a,c$, and the same color $B$. The trace over quantum directions and colors sums the second derivative in a constant link $U=\exp(sX)$ of a single direction $j$ and basis color $X$. On a plaquette containing directions $1$ and $j\ne1$, put $z=\exp(it\delta_{j0})$, $H=a+c$, and $H'=za+z^{-1}c$. Up to orientation and a cyclic permutation, the original chart gives the Wilson plaquette

$$
U e^{H'B} U^{-1} e^{-HB}.
$$

Reversing orientation leaves the Wilson cost invariant. If the quantum direction is $1$, the two constant quantum links give only a conjugation of the background plaquette. A plaquette missing the background or quantum direction gives zero mixed variation. The four-leg part of the bare-jar condition $\mathrm{Jar.grey}$ and $\mathrm{drinkLocate}$ identify the mixed Fourier derivative per site with the bare two-insertion arch on the grid. Continuity extends the same identity to real $t$. [Product link chart](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L126-L135) · [Fourier normalization](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean#L100-L114) · [Bare jets](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean#L475-L495)

In the $ac$ coefficient, the $(H')^2$ and $H^2$ terms of the exponential both multiply $\operatorname{tr}(B^2)$, independent of $s$. The $H'H$ term of the Wilson cost is $H'H\,\Re\operatorname{tr}(UBU^{-1}B)/G.\mathrm{repDim}$. The complex Fourier phases multiply the real Taylor coefficients. Differentiating the exact exponential chart gives

$$
\begin{aligned}
\left.\partial_s^2\partial_a\partial_c\,G.\mathrm{price}\right|_0
&=(z+z^{-1})\frac{\Re\operatorname{tr}([X,[X,B]]B)}{G.\mathrm{repDim}}
=(z+z^{-1})\|[X,B]\|^2 .
\end{aligned}
$$

The source sum over quantum colors gives $G.\mathrm{casimir}$, denoted by $C_A$ below. The three quantum directions $j=0,2,3$ therefore contribute $2C_A\cos t,2C_A,2C_A$. [Color pairing](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L71-L77) · [Adjoint trace](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L14-L19)

For $\mathrm{matina}\,\mathrm{matina}^{\mathrm{rear}}$ and $\mathrm{matina}^{\mathrm{rear}}\,\mathrm{matina}$ the two direct two-leg terms vanish because $\mathrm{matina.tab}(0)=0$. In each of the two remaining products, $\mathrm{matina.spot}$ has only direction $1$ and equals $-\mathrm{tintX}(b)$ there. Its phase is $1$ on the axial momenta $0,\pm t e_0$. Each product has trace $\operatorname{tr}(\mathrm{tintX}(b)\mathrm{tintX}(b)^T)=C_A$, so the vector gauge-fixing trace is $2C_A$. Reversing the order gives the same scalar ghost arch trace $2C_A$. [Film multiplication and reversal](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Syntax.lean#L198-L209) · [Vacuum symbol and single insertion](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Leading.lean#L47-L59)

The regulator two-leg formula at $k=0$ has direct coefficient $-9\mu^{20}(\mu^2)^{-10}=-9$. Both one-leg products contain $\sin^2 k_1=0$. The scalar regulator trace is thus $-18C_A$, and the vector regulator contains four copies. The scalar inverse propagator at $k=0$ is $\mu^{-2}$. The exact traced kernels before momentum differentiation are

$$
\begin{aligned}
\operatorname{tr}(\mathrm{upperJet}_{v})(t)
&=\frac{C_A}{\mu^2}\,[2\cos t+4+2-4\cdot18]
=\frac{C_A}{\mu^2}(2\cos t-66),\\
\operatorname{tr}(\mathrm{upperJet}_{g})(t)
&=\frac{C_A}{\mu^2}(2-18)=-\frac{16C_A}{\mu^2}.
\end{aligned}
$$

The ordinary second derivatives are $-2C_A/\mu^2$ and zero. Thus the vector determinant weight $1/4$ gives $d=-C_A/2$ as the coefficient of $\mu^{-2}$. [Regulator arch](OctoberBareRegulatorTadpoleTrace.lean) · [Four vector copies](OctoberBareVectorRegulator.lean)
