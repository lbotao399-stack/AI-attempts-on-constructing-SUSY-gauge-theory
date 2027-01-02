# What is held fixed in the first gauge integral?

[Target](../formal/overlay/Paper/Target.lean) · [Step 8](main.tex) · [Local estimate](conditional.md) · [Absolute source bounds](large-fields.md)

The gauge side is $2N$ and the gluino side is $N$. A site $x$ of the
gluino corresponds to $2x+\mathbf 1$ on the fine grid, where
$\mathbf 1=(1,1,1,1)$. For a positive direction $i$ write $U_1,U_2$
for the consecutive fine links from that site. Keep

$$
 V(x,i)=U_1 U_2 .
$$

This is an SU(2) element. The adjoint matrix and the antiperiodic sign
are applied later in the hopping operator. The variables $V$ are
independent Haar variables **before** putting in the action. The
integral at fixed $V$ changes both the gauge weight and the sources.

## Product Haar measure

Draw a fresh fine field $U$ and a retained field $V$, all links
independent with Haar probability. In each pair replace the first
link by $V(x,i)U_2^{-1}$. Leave all other links unchanged. Denote the
result by $\texttt{insert}(V,U)$. Each first link belongs to exactly one pair.
Its base has four odd coordinates. Each second link has one even
coordinate at its base. In particular no overwritten link is read as a
second link, even at $N=1$.

Conditionally on all untouched links the replacements are independent
Haar variables by right invariance. Thus the whole new field has the
original product law, and its two-link products are exactly $V$. For
every integrable fine observable $F$,

$$
 \int F(U)\,dU=\int dV\int dU\ F(\texttt{insert}(V,U)).
$$

The inner integral keeps the old first links as dummy variables of
total mass one. [`Retained.law` and `disintegrate`](../formal/overlay/Paper/Retained.lean)
prove the measure identity on the two actual periodic grids.
The proof also gives `projection` for the two-link map itself.

## Which weight is left?

Write $W_\beta(U)$ for the product over all fine plaquettes of the
article's one-plaquette weight with cutoff radius $\varepsilon_0$. The density with respect to $dV$ is

$$
 W_{\rm eff}(V)=\int W_\beta(\texttt{insert}(V,U))\,dU .
$$

It is continuous by compactness and nonnegative. It is positive precisely
when some lift of $V$ has positive weight. Indeed every lift can be used
as the integration variable at which `insert` returns that lift. An open
neighborhood of a positive value has positive Haar measure. Conversely
a positive integral requires a positive value. Thus the identity has
positive density. Every plaquette of a positive-density $V$ lies within
$4\varepsilon_0$ of one by the [four-square bound](regulator.md).

A gauge rotation $t$ of the retained sites extends to $T$ on the fine
grid by taking $T(2x+\mathbf 1)=t(x)$ and $T=1$ elsewhere. In each pair,

$$
 t(x)V(x,i)t(x+\hat i)^{-1}
   [T(2x+\mathbf 1+\hat i)U_2t(x+\hat i)^{-1}]^{-1}
 =t(x)V(x,i)U_2^{-1}T(2x+\mathbf 1+\hat i)^{-1}.
$$

Thus `insert` commutes with the two gauge changes. Integrating the
fine gauge change gives $W_{\rm eff}(tV)=W_{\rm eff}(V)$, where $tV$
denotes gauge transformation. [`Marginal.lean`](../formal/overlay/Paper/Marginal.lean)
also proves equality of the total masses. None of these properties
identifies $W_{\rm eff}$ with a product of Wilson factors on the
retained squares.

## Keep the source inside the fibre integral

For an ordered exterior polynomial $F$ with bounded measurable
coefficients write

$$
 A_F(V)=\int (W_\beta F)(\texttt{insert}(V,U))\,dU .
$$

Integrate each scalar coefficient. Every linear functional of the
result is the integral of that functional. At fixed $V$ the Gaussian
$e^{\lambda^T C D(V)\lambda/2}$ is independent of the integration
variable. Here $D(V)$ uses exactly the signs at the target cut. Taking
the top coefficient in the target order gives

$$
 I_\beta(F)=\int dV\ \operatorname{Berezin}
     \left(e^{\lambda^T C D(V)\lambda/2} A_F(V)\right),
 \qquad
 A_1(V)=W_{\rm eff}(V)\,1 .
$$

[`FineSource.lean`](../formal/overlay/Paper/FineSource.lean) proves
these equations for the literal `latticeIntegral`, and $A_F(V)=0$
on every zero of $W_{\rm eff}$. If the observable already depends only
on $V$ and the gluino, it factors out. In particular the subtraction of
six in the two bilinears stays unchanged. The single forward fine
plaquette in a curvature–gluino field does **not** factor out.

For example take $V=1$ and start with all fine links equal to one.
Turn the first $i$-link of a pair by $e^{\mathrm i\theta\sigma_3}$ and
the second by its inverse. This keeps all the transports fixed. A
forward $i,j$ plaquette at that odd root, $j\ne i$, reads
$e^{\mathrm i\theta\sigma_3}$. Its third color component is

$$
 \frac{\operatorname{tr}(\sigma_3 e^{\mathrm i\theta\sigma_3})}
 {2\mathrm i}=\sin\theta .
$$

For all sufficiently small $\theta$ the fine weight is positive.
Under the conditional pure gauge law at $V=1$ the component has
zero mean by constant conjugation reversing $\sigma_3$, and strictly
positive second moment by continuity. In two curvature–gluino insertions
at this site with distinct spin labels $\alpha,\beta$, this is the
coefficient of the ordered word $\lambda_\alpha^3\lambda_\beta^3$
after dividing by the positive gauge density. Multiplying the two
separate averages would give zero. Keep the full polynomial $A_F$,
even for coincident marks.

The normalized correlation uses $I_\beta(F)/I_\beta(1)$ **after**
the outer integral. Neither the fibre weight nor an individual
background Pfaffian is required to be invertible.
