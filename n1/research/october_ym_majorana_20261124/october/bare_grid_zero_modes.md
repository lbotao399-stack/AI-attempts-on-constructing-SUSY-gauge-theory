# Exact zero modes of the regulated Wilson determinant

Fix a simple $G$, a fixed color $b$, $0<\mu\le1$, and $H.\mathrm{grey}$, $H.\mathrm{fees}(\sigma,M)$, $\sigma>0$. The transverse external momentum is $p=te_0$, with mark $(\mathrm{coord}(1),b)$. At internal momentum $k=0$ the source symbol satisfies

$$
\mathrm{stone}(0)=0,\qquad
\mathrm{throne}(\mu,0)=0+\frac{\mu^{20}}{(0+\mu^2)^9}=\mu^2.
$$

At $t=0$ both vacuum inverses therefore equal $\mu^{-2}$ times the identity. The exact transverse ghost one-leg vertex contains $\sin k_1$. The two routings have incoming momenta $0,p$, both with coordinate 1 equal to zero. Hence each ghost vertex vanishes for all $t$. The ghost bubble vanishes before differentiation. The exact ghost tadpole second derivative also contains $\sin^2 k_1$, so $B_g(\mu,0)=T_g(\mu,0)=0$. [Propagator](OctoberBareComplex.lean#L25) · [One-leg insertion](OctoberBareGhostVertex.lean#L104) · [Exact scalar tadpole](OctoberBareRegulatorTadpoleDerivative.lean#L108) · [Ghost zero-mode proof](OctoberGridZeroModes.lean#L71)

The vector regulator acts diagonally by the ghost regulator on each of the four vector components. The unregulated ghost vertex and its regulated counterpart both vanish at these routings, so the one-leg regulator correction also vanishes. Write $V_+(t)$ and $V_-(t)$ for the remaining unregulated vector vertices $\mathrm{granary}(G,H.\mathrm{cast}).\mathrm{spot}$ at $(p,0)$ and $(-p,p)$. The first-derivative matching in `howlin` gives their value and derivative at zero. The orbital part vanishes at both routings, and `braidVec` gives

$$
V_+(0)=V_-(0)=0,\qquad
V_+'(0)=\mathrm{plaid}(1)\otimes\mathrm{tintX}(b),\qquad
V_-'(0)=\mathrm{plaid}(-1)\otimes\mathrm{tintX}(b).
$$

Here the tensor product is the submitted matrix `flail`. The axis trace is $-8$, and the color trace is $-G.\mathrm{casimir}$. The first derivative and the value of $\mathrm{tr}(V_-V_+)$ vanish at zero, so differentiation of either inverse propagator contributes zero. The two derivatives hitting distinct vertices give

$$
B_v(\mu,0)=\left.\frac{d^2}{dt^2}\frac{\mathrm{tr}(V_-(t)V_+(t))}
 {\mathrm{throne}(\mu,0)\,\mathrm{throne}(\mu,p)}\right|_{t=0}
=\frac{2(-8)(-G.\mathrm{casimir})}{\mu^4}
=\frac{16G.\mathrm{casimir}}{\mu^4}.
$$

[Zero-mode spin proof](OctoberGridZeroModes.lean#L89) · [Regulator components](OctoberBareVectorRegulator.lean#L30) · [First derivatives](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Leading.lean#L251-L271) · [Axis and color traces](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L14-L60)

For the vector tadpole, the differentiated regulator trace is four times its ghost counterpart. The direct unregulated ghost two-leg vertex is independent of $t$, so the differentiated ghost regulator trace vanishes. Writing $a=(\mathrm{coord}(1),b)$, the surviving vector term is exactly

$$
T_v(\mu,0)=\mu^{-2}\left.\frac{d^2}{dt^2}\mathrm{tr}\big[\mathrm{granary}(G,H.\mathrm{cast}).\mathrm{arch}(a,a,-p,p,0)\big]\right|_{t=0}.
$$

The derivative is a fixed finite number independent of $\mu$ and the torus side $n$. Multiplication by the source grid weight $n^{-4}$ and the determinant weights gives $-4G.\mathrm{casimir}/(n\mu)^4$ for the vector bubble and $\mathrm{Re}\,T_v(\mu,0)/(4n^4)$ for the vector tadpole. Both ghost contributions are zero. [Vector tadpole proof](OctoberGridZeroModes.lean#L204) · [Vector–scalar relation](OctoberBareVectorRegulator.lean#L68) · [Fixed analytic two-leg insertion](OctoberBareVectorTadpole.lean#L20) · [Kernel receipt](grid_zero_modes_replay.json) · [Grid normalization](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L16-L19)

The explicit unregulated arch evaluation gives $T_v(\mu,0)=-2 C_A/\mu^2$. [Plaquette and gauge-fixing calculation](axial_zero_tadpole_review.md)
