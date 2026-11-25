# Strict Wilson response for every simple source group

Simplicity supplies two generators $X,Y$ in the source matrix Lie algebra with $XY-YX\ne 0$. If all group elements commuted, their one-parameter subgroups would obey

$$
e^{tX}e^{sY}=e^{sY}e^{tX}
\quad\Longrightarrow\quad
e^{tX}Y=Ye^{tX}
\quad\Longrightarrow\quad XY=YX,
$$

by differentiation first at $s=0$, then at $t=0$. Thus two links $u,v$ satisfy $uv\ne vu$. Assign $u,v$ in coordinate directions $0,1$ at every site and the identity in directions $2,3$. On every positive side $n$, including $n=1$, the plaquette in the $(0,1)$ plane has value $uvu^{-1}v^{-1}\ne 1$.

For a link value $w$, $G.\mathrm{mat}(w)$ is the faithful defining matrix and $G.\mathrm{repDim}$ its dimension. The source identity

$$
2G.\mathrm{price}(w)
=\frac{\|G.\mathrm{mat}(w)-1\|_{\mathrm F}^2}{G.\mathrm{repDim}}
$$

gives a positive plaquette action for this commutator. All plaquette actions are nonnegative, so the configuration has $E>0$. The identity-link configuration has $E=0$.

Product probability Haar gives positive mass to every nonempty open subset of the finite link space. Its Wilson density $e^{-\beta E}/Z(\beta)$ is strictly positive at every real bare inverse coupling $\beta$. If $\operatorname{Var}_\beta(E)=0$, then $E=\langle E\rangle_\beta$ almost everywhere under both measures. Continuity makes the equality pointwise, contradicting the two configurations. Consequently each positive plaquette $P$ obeys

$$
\frac{d}{d\beta}\langle E\rangle_\beta=-\operatorname{Var}_\beta(E)<0,
\qquad
\frac{d}{d\beta}\langle G.\mathrm{price}(U_P)\rangle_\beta
=-\frac{\operatorname{Var}_\beta(E)}{6n^4}<0.
$$

At fixed cutoff and period, the campaign's shooting order on $[3\bar\beta/4,5\bar\beta/4]$ gives the following strict inequalities for any successful bare trials $\beta,\gamma$ at respective coarse targets $b,c$.

$$
b<c
\quad\Longrightarrow\quad
\beta<\gamma,
\qquad \langle E\rangle_\gamma<\langle E\rangle_\beta,
\qquad \langle G.\mathrm{price}(U_P)\rangle_\gamma
<\langle G.\mathrm{price}(U_P)\rangle_\beta.
$$

[Variance and monotonicity](OctoberWilsonPositiveVariance.lean) · [Successful trials](OctoberStrictShootingEnergy.lean)
