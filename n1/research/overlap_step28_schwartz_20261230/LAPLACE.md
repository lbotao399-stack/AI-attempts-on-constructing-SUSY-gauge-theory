# Concentration in the actual Wilson integral at the cold coarse field

[Exact coordinates](TREEHAAR.md) · [Global tree estimate](FOREST.md) · [Integrated rate](GAUGERATE.md) · [Extrema](OPTIMUM.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

Fix $N$ and any `Paper.IsCutoff` function $c$. All limits below
are for real $\beta\to+\infty$. Let $F$ denote the $45N^4$ free
links in the relative tree gauge. In this note the coarse field is
one. Use
\[
 A(F)=\sum_p(1-\tfrac12\operatorname{Re}\operatorname{tr}U_p),
 \quad q(F)=\prod_p c(U_p),\quad U=\operatorname{fill}(1,F).
\]
Each square occurs once, with $\mu<\nu$. Thus $4A$ is `Tree.wilson`.
Writing $m$ for the number of squares, the [exact split](ChargeLimit/LaplaceWeight.lean)
is $D_{\beta,c}(1)=e^{\beta m} Z_\beta$, where
$Z_\beta=\int q e^{-\beta A}\,dF>0$. The measure $dF$ is product
probability Haar.

## What is proved

For continuous real $f$, [`gibbs` and `gibbs_remainder`](ChargeLimit/LaplaceGibbs.lean)
give
\[
 \mathbb E_\beta f =
 \frac{\int f q e^{-\beta A}\,dF}{Z_\beta}\longrightarrow f(1),
 \qquad
 f=o(A^k)\ \Longrightarrow\ \beta^k\mathbb E_\beta f\longrightarrow0 .
\]
Here $k$ is any natural number. The precise hypothesis `Vanishes k f`
requires $|f|\le\epsilon A^k$ throughout some neighborhood of one,
including one itself, for each $\epsilon>0$.

The [stronger reading](ChargeLimit/LaplaceConcentration.lean)
$L_\beta f=Z_\beta^{-1}\int f e^{-\beta A}\,dF$ permits factors
arising from derivatives of the cutoff. It satisfies
$L_\beta f\to f(1)/q(1)$ and the same scaled vanishing statement.
All [moments](ChargeLimit/LaplaceMoment.lean)
$\beta^k L_\beta(A^k)$ are bounded for large $\beta$.
No inverse of $q(F)$ occurs in these integrals.

## Two estimates that control the entropy

Write $v(r)$ for the Haar mass of the ball
$\max_e\|F_e-1\|_{\mathrm{op}}<r$ and $d$ for the real dimension
of the product of ambient complex two-by-two matrix spaces. We use
the ambient dimension only for an upper bound on volume growth.

1. [`doubling`](ChargeLimit/LaplaceVolume.lean) proves
   $v(Rr)\le (2R+1)^d v(r)$ for all $R,r>0$. To see the
   [Fubini argument](ChargeLimit/LaplaceTube.lean), take links in
   the larger ball and thicken each point by an ambient ball of
   radius $r/2$. Each ambient center sees either no group point or
   a set contained in the radius-$r$ ball of one such point.
   By unitary translation this costs at most $v(r)$. Comparing
   the ambient volumes gives the bound. In particular
   $v(r)\ge (r/(6+r))^d$ since the radius-three ball contains
   the whole group.
2. The [nonlinear gauge estimate](ChargeLimit/LaplaceAction.lean)
   gives $\|F_e-1\|^2\le128 A(F)$ everywhere. In the radius-$r$
   ball every plaquette chord is at most $4r$, so
   $A(F)\le8m r^2$. These estimates apply to the original
   finite-angle action over the whole fixed fiber.

For $r=\beta^{-1/2}$, continuity and $q(1)>0$ give
$Z_\beta\ge q(1)e^{-8m}v(r)/2$ for large $\beta$.
To see the matching upper bound for the *uncut* integral
$I(\beta)=\int e^{-\beta A}\,dF$, take $K=2\cdot5^d$,
$R=256K+1$. [Outside the radius-$Rr$ ball](ChargeLimit/LaplaceHeat.lean)
one has $\beta A\ge2K$, hence
\[
 I(\beta)\le v(Rr)+e^{-K}I(\beta/4).
\]
The [finite dyadic induction](ChargeLimit/LaplaceDyadic.lean)
starts when the radius exceeds three and uses
$2e^{-K}5^d\le1$. It yields $I(\beta)\le2(2R+1)^d v(r)$.
In particular [`comparison`](ChargeLimit/LaplaceComparison.lean)
bounds $I(\beta/4)/Z_\beta$ by a constant depending on $N,c$.

Finally $x^ke^{-x}\le2^kk!e^{-x/4}$ for $x\ge0$ gives the
moment bound. [Compactness away from the unique zero](ChargeLimit/LaplaceLocal.lean)
upgrades the local hypothesis to
$|f|\le\epsilon A^k+M_\epsilon A^{k+1}$, which proves scaled
vanishing. Subtracting $f(1)q/q(1)$ gives the continuous limit.

These constants depend strongly on the period. No estimate here
controls a thermodynamic limit or removes sign cancellations in the
Berezin integral. The positivity used is that of the gauge integral
conditioned at the identity.
