# Simplicity in the defining representation of SU(2)

Let $I$ be a real Lie ideal in the defining matrix Lie algebra. For $X\in I$ and any Lie algebra element $Y$, write $x,y$ for their color coordinates in the October trace inner product. Differentiating $\det\exp(tX)=1$ at $t=0$ gives $\operatorname{tr}X=0$. The same holds for $Y$. The two-by-two Cayley–Hamilton identity and its polarization give

$$
2X^2=\operatorname{tr}(X^2)\mathbf1,\qquad
XY+YX=\operatorname{tr}(XY)\mathbf1.
$$

With $[X,Y]=XY-YX$ and $\operatorname{tr}(XY)=-2\langle x,y\rangle$, this yields

$$
\begin{aligned}
[X,[X,Y]]&=X^2Y+YX^2-2XYX\\
&=2\operatorname{tr}(X^2)Y-2\operatorname{tr}(XY)X\\
&=4\langle x,y\rangle X-4\langle x,x\rangle Y.
\end{aligned}
$$

Since $[Y,X]\in I$, also $[X,[X,Y]]\in I$. For $X\ne0$, positivity of the real color inner product gives

$$
Y=\frac{4\langle x,y\rangle X-[X,[X,Y]]}{4\langle x,x\rangle}\in I.
$$

Thus every nonzero ideal equals the Lie algebra. If all brackets vanished, every adjoint map would vanish and the defining adjoint-trace expression for the Casimir would give zero. Its evaluated value is eight. This proves both clauses of `YangMills.su2.IsSimple`. [Matrix and ideal proof](SU2Ideal.lean) · [Casimir evaluation](SU2Dimension.lean) · [Public theorem](OctoberSU2Simple.lean) · [Compilation receipt](su2_ideal_replay.json)
