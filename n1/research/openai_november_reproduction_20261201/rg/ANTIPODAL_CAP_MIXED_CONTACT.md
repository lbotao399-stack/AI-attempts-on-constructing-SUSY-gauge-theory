# A matched adjoint cap value can miss the mixed source contact

Even when a small flat-output cap and the original terminal heat
give asymptotically equal unmarked adjoint plaquette values and
exactly equal first derivatives, their normalized mixed responses
can differ at order one. This is a conditional one-pivot calculation
within the original terminal kernel and its rooted cap change.

Freeze the three return links to the identity so the plaquette equals
the pivot \(V\). Cap at \(C=I\) with angle \(r\). In unit quaternion
coordinates let \(t=w_0\) for \(V=w\), \(c=\cos r\), and use
\(F(V)=\chi_1(V)=4t^2-1\). Choose the original predictor
\(Q(u,v)=-\exp((u+v)e_3)\) with \(e_3\) a unit imaginary quaternion,
and original normalized heat proportional to
\(\exp(\kappa\langle V,Q\rangle)\). The full mean is
\(a_1[1+2\cos(2(u+v))]\), with \(a_1=1+O(\kappa^{-1})\).
Both first derivatives are zero and the mixed derivative is \(-8a_1\).

At zero sources the normalized cap radial density is proportional to
\(\sqrt{1-t^2}\exp(-\kappa t)\) on \([c,1]\). Angular variables
are uniform. The bare first scores are both \(-\kappa w_3\);
the bare mixed logarithmic score is \(\kappa t\).
The exact normalized mixed derivative therefore is
\[
 \kappa\operatorname{Cov}_c(F,t)
 +\kappa^2\operatorname{Cov}_c(F,w_3^2)
 =\kappa\operatorname{Cov}_c(4t^2-1,t)
   -{4\kappa^2\over3}\operatorname{Var}_c(1-t^2).
\]
Here the first normalized responses both vanish by angular symmetry
and \(\mathbb E[w_3^2\mid t]=(1-t^2)/3\). This includes the
derivative of the cap normalization.

Put \(B=\kappa(1-c)\), \(Y=\kappa(t-c)\). Its density is proportional to
\[
 e^{-y}\sqrt{1-y/B}\sqrt{1+y/[\kappa(1+c)]}
 \mathbf 1_{[0,B]}(y).
\]
For \(c\ge0\), the product of the two roots is at most one.
It differs from one by \(O(y/B)\) on \(0\le y\le B/2\), and
the remaining error is exponentially small in \(B\) after polynomial
weights. Thus its first four moments are \(k!+O_k(B^{-1})\).
In particular
\(\kappa\operatorname{Cov}_c(4t^2-1,t)=O(\kappa^{-1})\) and
\[
 \kappa^2\operatorname{Var}_c(1-t^2)
   =4c^2+O(\kappa^{-1}+B^{-1}).
\]
The values at zero sources differ by \(O(r^2+\kappa^{-1})\) and
the first derivatives agree exactly. But as \(r\to0\),
\(\kappa r^2\to\infty\), the mixed cap-minus-full response tends to
\(+8/3\) with error \(O(r^2+\kappa^{-1}+B^{-1})\). This includes
the working cap radius \(r^2\asymp\log(\kappa)/\kappa\).
The adjoint plaquette does not distinguish the two central predictors
in the limiting values; the normalized source contacts do. Recentring
at \(-I\) would change the fixed original output chart.

This is a counterexample to a uniform replacement based only on
small adjoint values and first responses on a chart. It motivates
correcting the full fused derivative before comparison. It does not
weight these frozen predictors under the signed fine history or give
a quantitative mixed error for that history.
