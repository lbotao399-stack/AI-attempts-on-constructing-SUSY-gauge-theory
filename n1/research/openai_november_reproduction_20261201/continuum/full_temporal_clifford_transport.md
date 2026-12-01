# Full temporal Clifford transport and a once-improved disjoint charge

Use the actual original sources, sign, and temporal projectors in Eq. (2) of
[the pinned inside-clover identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_signed_overlap_20261201/source/complete_inside_clover_source_identity.md).
Let $T_\mu^\dagger=T_\mu^{-1}$ be the covariant shift on curvature,
$\Delta_\mu=T_\mu+T_\mu^\dagger-2$, and
$\nabla_\mu=(T_\mu-T_\mu^\dagger)/2$. Write
$[G,P]=\sum_{\boldsymbol x,a}\gamma(G^a)P\lambda^a$; this is notation
for a source, not a commutator. $C,D$ are the untransported one-step
time average and difference of a gauge-invariant mark.

## Exact time reindexing; no dropped electric leaf

In the forward temporal remainder move from the old site $x$ to the
actual gluino site $x+\hat0$. Unitarity of the adjoint transport moves
$T_0F-F$ to $F-T_0^\dagger F$; it does not change the right
projector. This gives $(C+D)B_+$.
The backward term gives $(C-D)B_-$, where
\[
 B_+=\tfrac12[F-T_0^\dagger F,1-\gamma_0],\qquad
 B_-=\tfrac12[F-T_0F,1+\gamma_0].
\]
All four electric clover leaves remain in $F$ at their actual time
arguments. The AP sign crosses a seam with the gluino in the original
forward or backward continuation. Consequently
\[
 \Phi_0=CZ+DY,\quad
 Z=-\tfrac12[\Delta_0 F,1]-[\nabla_0F,\gamma_0],\quad
 Y=[\nabla_0F,1]+\tfrac12[\Delta_0F,\gamma_0].
\]
In particular the curvature-difference term with one gamma has the same
minus sign as the spatial reindexed term. This sign is lost if a
forward temporal Wilson projector is swapped with the backward one
when shifting the named basepoint.

Set
\[
 L=-\tfrac12\sum_{\mu=0}^3[\Delta_\mu F,1],\quad
 K=-\sum_{\mu=0}^3[\nabla_\mu F,\gamma_\mu].
\]
The full remainder is therefore **exactly**
$\Phi=L+K+(C-1)Z+DY$. For $Q_A=S_0+A T_0$ and
$\xi=1-A/2$, define the auxiliary odd trial
$\widetilde Q_A=Q_A+\xi Y-(A/2)\gamma_0\chi$.
The disjoint native EOM gives
\[
 D\widetilde Q_A=\xi\bigl((C-1)(\chi-Z)-m\chi-L-K\bigr).
\]
In fact $\widetilde Q_A=\xi(S_0+Y)$; the correction trades away\nindependent tuning of the trial mixing. The trial at $A=2$ is identically\nzero; no argument based on
choosing that mixing parameter yields a margin. This changes only a
trial column of the projector test: the physical probe remains the
original $\chi$, and one must independently control the new trial's
true angle with it. $Y,Z$ are finitely supported multitime marks,
including the displaced temporal electric leaves. Use common-width
padding before projecting; keep gluino and every gauge leaf off the
remote seam. No same-slice identity replacing the Berezin contact by
zero is used.

## All four cubic Clifford channels have no linear curvature

For $\alpha<\beta<\gamma$, the coefficient in $K$ of
$\gamma_\alpha\gamma_\beta\gamma_\gamma$ is
\[
 -\mathcal B_{\alpha\beta\gamma},\qquad
 \mathcal B_{\alpha\beta\gamma}
 =\nabla_\alpha F_{\beta\gamma}
  +\nabla_\beta F_{\gamma\alpha}
  +\nabla_\gamma F_{\alpha\beta}.
\]
This includes all three temporal-electric triples. For example
$\mathcal B_{0ij}=\nabla_0F_{ij}-\nabla_i F_{0j}+\nabla_j F_{0i}$;
the minus sign in the middle is fixed by the antisymmetric curvature.
In each cyclic linearized term of the full four-leaf clover, the
midpoint multiplier contains the same factor
$\cos(p_\alpha/2)\cos(p_\beta/2)\cos(p_\gamma/2)$; the
remaining factors are the exact cubical discrete curl of the curl.
This holds at every periodic gauge momentum. It uses the time
reindexing above, not a Taylor approximation to the shifted gluino.
Apply a spanning-tree gauge on a fixed contractible 4d patch containing
the links of this coefficient; every chord loop is a product of a
bounded number of conjugated elementary faces. Taylor at the flat
configuration and compactness therefore give, on the original compact
field space,
\[
 \max_{\alpha<\beta<\gamma}|\mathcal B_{\alpha\beta\gamma}|
 \le C(\max_{p\ {
m in\ patch}}\|I-U_p\|)^2 .
\]
This pointwise statement does not itself assert positive common-time
measure for such multi-time coefficients at signed mass, or supply the
reflected norm of the corresponding marked source. The earlier
single-slice Maxwell argument still applies to the purely spatial
triple only. In $K$, the Clifford-vector coefficients are exactly
$-\sum_{\mu\ne\nu}\gamma_\nu\nabla_\mu F_{\nu\mu}$;
they do have linear terms. The Wilson even term $L$ also has a
linear term. The flat time-space Bianchi cancellation does not
estimate either of these or $m\chi$.

## Physical time averaging gain

Take integer $H>2h$ and sandwich the actual marked operators between
the same thermal transfer factors as in the native projector test, at
admitted separations $s\pm H$. Fixed-width padding of all source
marks lets one compare their amplitudes in the same spectral space.
For $X=\chi-Z$, the $W_h(C-1)X$ term is bounded at the original
$N^3Z_N$ scale by
\[
 \frac{8h}{e^2(H-2h)^2}
 \sqrt{G_X(s-H)+G_X(s+H)}
\]
via the exact two-arc comparison. Thus the entire once-improved trial
has no naked temporal first-derivative or temporal-averaging remainder
in its wide defect; there is a true $1/N$ gain for $H,h\asymp N$
in this part. The remaining complete source
$m\chi+L+K$ has the width bound
$h\sqrt{G_{m\chi+L+K}(s-H)+G_{m\chi+L+K}(s+H)}$.
A gain in this joint norm and a nonzero physical mixed angle are
still needed for X3/X5. No score credit is proposed.
