# Exact axial numerator of the Wilson vector bubble

Take a fixed bare Wilson jar with positive analytic strip, a simple gauge group $G$ and external color $b$. Let the external field have direction $1$ and momentum $p=t e_0$. For real axial loop momentum $k=k_0e_0$, write $z=e^{it}$, $v=e^{ik_0}$ and $w=(zv)^{-1}$. The background, outgoing quantum and incoming quantum modes have respective momenta $p,-(k+p),k$. Their phases on a forward shift by $e_0$ are $z,w,v$.

## Third variation of the original plaquette

Write $B,X,Y$ for the color matrices of these three modes, with basis colors $b,x,y$. If $D=G.\mathrm{repDim}$, the source color pairing gives $-\Re\operatorname{tr}(B[X,Y])/D=-\mathrm{tintX}(b)_{xy}$. Skew-adjointness gives $\Re\operatorname{tr}(BXY)=-\Re\operatorname{tr}(BYX)$. Thus the cubic cost of the ordered color word $BXY$ is $-\mathrm{tintX}(b)_{xy}/2$, and that of $BYX$ is $+\mathrm{tintX}(b)_{xy}/2$. These identities concern real color matrices. The Fourier phases subsequently multiply their real third-derivative coefficients by complex multilinearity. [Gauge cost](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean#L112) · [Color pairing](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L71-L77) · [Source adjoint matrix](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L480-L484)

Only the $(0,1)$ plaquette contributes. A plaquette missing direction $1$ has zero background insertion. On a plaquette containing direction $1$ and missing direction $0$, every axial wave is constant on that plaquette. The group word is then a commutator with zero linear variation at the identity. Its Wilson cost has zero first derivative at the identity, so its third variation in the links vanishes. The $(0,1)$ link order from $\mathrm{pious}$, $\mathrm{pliant}$ and $\mathrm{streamS}$ is

$$
e^{Q_0}e^{Q'_1}e^{zhB}e^{-Q_0}e^{-hB}e^{-Q_1}.
$$

Here $h,s,u$ are the background, outgoing and incoming amplitudes. The direction-$0$ link sees identical fields at its two corners, which differ by $e_1$. The direction-$1$ links see $Q_1$ at the base and $Q'_1$ one step in direction $0$. The mixed coefficient of $hsu$ is the source third derivative, with no factorial. [Ordered link chart](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L126-L135) · [Corner offsets and variation](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L181-L235)

For outgoing direction $0$ and incoming direction $1$, insert $Q_0=sX$, $Q_1=uY$, $Q'_1=vuY$. Cycling $B$ to the first position in the trace, the coefficient linear in $h$ has the word

$$
B\left(z e^{-sX}e^{-uY}e^{sX}e^{vuY}
        -e^{-uY}e^{sX}e^{vuY}e^{-sX}\right).
$$

Its $su$ coefficient is $(z-v)B[X,Y]$. Hence the $01$ entry of $\mathrm{perigee}$ is $(v-z)\mathrm{tintX}(b)_{xy}$. Exchanging the two quantum legs exchanges $w,v$ and negates the color matrix entry, giving $(z-w)\mathrm{tintX}(b)_{xy}$ in the $10$ entry.

For two direction-$1$ legs use $Q_0=0$, $Q_1=sX+uY$, $Q'_1=wsX+vuY$. The linear background term is $(z-1)\operatorname{tr}(Be^{-Q_1}e^{Q'_1})$. The two squares in the quadratic exponential expansion have zero mixed real color trace, since their coefficients multiply $XY+YX$. The product $-Q_1Q'_1$ gives $-vXY-wYX$. Its Wilson cost is $(z-1)(v-w)\mathrm{tintX}(b)_{xy}/2$. For two direction-$0$ legs, $Q_1=Q'_1=0$ and the linear background trace reduces by conjugation invariance to $(z-1)\operatorname{tr} B$, independent of $Q_0$.

## Gauge fixing and the two routings

The source $\mathrm{recordingA}$ contributes $(1-zv)\mathrm{tintX}(b)_{xy}$ to the $01$ entry and $(v^{-1}-1)\mathrm{tintX}(b)_{xy}$ to the $10$ entry. Let $M(p,k)$ be the axis matrix multiplying $\mathrm{tintX}(b)$ in the full unregulated one-insertion vertex. The only nonzero block is

$$
M(p,k)\big|_{0,1}=
\begin{pmatrix}
0 &(1+v)(1-z)\\
(1+w)(z-1)&(z-1)(v-w)/2
\end{pmatrix}.
$$

[Gauge-fixing vertex and bare matching](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Leading.lean#L95-L138) · [Plaquette identification for real momenta](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L288-L290)

For $d=2-z-z^{-1}=2-2\cos t$, substituting $v=1$ and $v=z^{-1}$ gives, respectively,

$$
M(p,0)\big|_{0,1}=\begin{pmatrix}0&2(1-z)\\ z-z^{-1}&-d/2\end{pmatrix},
\qquad
M(p,-p)\big|_{0,1}=\begin{pmatrix}0&z^{-1}-z\\2(z-1)&d/2\end{pmatrix}.
$$

At either endpoint the reversed insertion has $M(-p,k+p)=-M(p,k)^\dagger$. The source color trace is $\operatorname{tr}(\mathrm{tintX}(b)^2)=-G.\mathrm{casimir}$. Consequently the numerator of the ordered, raw vector bubble at **each** endpoint is

$$
\begin{aligned}
\operatorname{tr}\big(\mathrm{granary.spot}(-p,k+p)\,\mathrm{granary.spot}(p,k)\big)
&=G.\mathrm{casimir}\left(4|1-z|^2+|z-z^{-1}|^2+\frac{d^2}{4}\right)\\
&=G.\mathrm{casimir}\left(4d+4d-d^2+\frac{d^2}{4}\right)
=G.\mathrm{casimir}\,d\left(8-\frac{3d}{4}\right).
\end{aligned}
$$

The scalar ghost one-insertion factor is $-2i\sin k_1=0$ at both routings. The regulated vector insertions therefore have the same numerator. [Color trace](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L14-L19) · [Regulator divided difference](wilson_regulator_pole_reconstruction.md)
