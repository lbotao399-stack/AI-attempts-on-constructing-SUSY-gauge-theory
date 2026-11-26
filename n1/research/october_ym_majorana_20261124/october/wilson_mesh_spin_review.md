# Source check of the first Wilson mesh coefficient

Independent Codex AI review on the pinned October construction. The source vertices `ghostC` and `vectorC` at external momentum $t e_0$ and transverse polarization $e_1$ have scalar factor $-2\mathrm i u_1$ multiplying the adjoint generator. For squared input and output momenta $s=|u|^2$, $y=|u+t e_0|^2$, the scalar regulator multiplies this factor by the first divided difference $f[s,y]$ of $f(s)=s+(1+s)^{-9}$. The vector spin matrix has entries $2\mathrm i t$ at row 1, column 0, and $-2\mathrm i t$ at row 0, column 1. Its trace is zero and reversing the external momentum reverses its sign. The ordered traces of the two vertices, including the closed adjoint color trace $-C_A$, therefore have numerators

$$
4C_Au_1^2 f[s,y]^2,
\qquad 16C_Au_1^2 f[s,y]^2+8C_A t^2.
$$

This reproduces `waveOrb` and `waveVec` for the unregulated first difference $1$. In the regulated tadpole each of the two routings contributes $4C_Au_1^2 f[s,y,s]$, where $f[s,y,s]$ is the second divided difference. The constant bare second vertex and its $f'(s)$ multiplier have zero fourth external derivative. The source identity `granite_axis_diagonal` gives four scalar copies in the vector regulator. The weights $-1/4,1/2,1/4,-1/2$ then give exactly the orbital and spin integrands used in the mesh calculation. [Source vertices](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Leading.lean#L132-L133) · [Ordered color traces](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L89-L101) · [Regulator insertions](OctoberBareTadpoleInsertions.lean) · [Four vector copies](OctoberBareVectorRegulator.lean)

After symmetrization the orbital divided difference is $[(\log f)'(y)-(\log f)'(s)]/(y-s)$. The exact averages on the unit three-sphere of $u_1^2u_0^{2k}$ for $k=0,1,2$ are $s/4,s^2/24,s^3/64$. They give the three coefficient functions $2s,s^2,s^3/10$ of $(\log f)^{(4)},(\log f)^{(5)},(\log f)^{(6)}$. Integration against $s\,ds$ gives $(-4+6-24/10)(\log f)'(0)=16/5$. The shifted radial cutoff produces an error bounded by $C R^{-2}$ on its annulus when taking the fourth derivative. The spin contribution is $24\int_0^\infty s^2[(1/f)']^2\,ds$. This confirms the strict positivity and the coefficient $7C_A/(192\pi^2)$ multiplying the sum of these two radial terms. [Symbolic replay](check_wilson_mesh_spin.py) · [Mesh derivation](funded_wilson_leading_mesh.md)

The spin integral also has an exact finite evaluation. Put $P(s)=1+s(1+s)^9$ and write $N(s)=s^2(1+s)^{16}(9-(1+s)^{10})^2$. Then $s^2[(1/f)']^2=N/P^4$. At each of the ten simple roots $\zeta$ of $P$, the simple-pole residue is

$$
\frac16\left.\frac{d^3}{ds^3}\left[N(s)\left(\frac{s-\zeta}{P(s)}\right)^4\right]\right|_{s=\zeta}.
$$

The quotient in parentheses extends analytically at $\zeta$. The residues sum to zero since $N/P^4$ decreases as $s^{-2}$. Consequently

$$
\int_0^\infty s^2[(1/f)']^2\,ds
=\frac{46379757019983328450}{277205054565890997363}
-\sum_{\substack{P(\zeta)=0\\\mathrm{polynomial\ roots}}}
\frac{\log(-\zeta)}6
\left.\frac{d^3}{ds^3}\left[N(s)\left(\frac{s-\zeta}{P(s)}\right)^4\right]\right|_{s=\zeta} .
$$

Use the principal logarithm. There is no nonnegative root and the terms from conjugate roots pair to real values. For the rational boundary, reduce $N/P^j$ for $j=4,3,2$ into $(A/P^{j-1})'$ plus a rational function with denominator $P^{j-1}$. At each step choose the polynomial of degree below ten satisfying $(j-1)AP'=-N\pmod P$, using the current numerator. Its integrated boundary is $-A(0)$ since $P(0)=1$. Exact polynomial division produces the fraction displayed above. [Hermite reduction replay](check_wilson_mesh_spin.py)
