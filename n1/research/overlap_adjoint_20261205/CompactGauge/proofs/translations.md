# Translating the same contacts

## One scalar from the reference

Use the two starts of [the joint limit](source_limit.md).
Let $Z$ be the normalized physical source polynomial
at the microscopic start on the product **reference**
including the central part. In left-source order let
$C$ be the numerical exponent of its scalar subtractions,
with the sign $Z=e^{-C}Z^{\rm ns}$. All other diagonal
terms are included in $Z^{\rm ns}$. Treat numerical
cycles as scalars with their actual convention. No
auxiliary or measured spectator enters this definition.
Write $T_v$ for simultaneous translation of all profiles
by $v$, transporting sections with their spin and
component signs.

At a microscopic translation $v\in a_N\mathbb Z^4$,
$Z^{\rm ns}(T_v f)=Z^{\rm ns}(f)$. Indeed the
coefficients of every starting stencil and its
diagonal profile derivatives are constant in its
root frame by ascent from translated parent
trees. At $N$ the stencils are unmasked. The
central smoothings, including the oriented
Whitney factors, are translates. A continuously
integrated pure vertex can be repartitioned into
the translated cells. Moving a spin seam has
determinant $(-1)^{4d}=1$ per changed site on
$d$ colors. Permutations of site blocks have
even determinant as well. The numerical products
on repeated positions carry the spin transition
of that whole word. These are changes of variables
on the original polynomial and use no normalized
propagator on a singular configuration.
The scalar placement alone uses the central
child over each level. It is invariant under
$a_0\mathbb Z^4$. This includes the exceptional
short-lift criterion, which depends on relative
positions. Fully integrated radial cycle corrections
are invariant under all translations.

Let $P_N$ be the arithmetic average on the
$H_N^4$ representatives of $a_N\mathbb Z^4$
modulo $a_0\mathbb Z^4$, chosen in $[0,a_0)^4$.
Take $K=\log Z$ in the nilpotent source variables.
$Z(0)=1$ and only even terms survive, so this
is a finite additive logarithm on such products.
The scalar change is fixed by

$$
 \begin{aligned}
 D_N&=C-P_N C=P_N K-K,\\
 \overline Z&=e^{D_N} Z=\exp(P_N K),&
 \overline Z_Y&=e^{D_N}Z_Y .
 \end{aligned}                                                      \tag{1}
$$

Here the overline on a functional indicates the
changed prescription. The second expression for
$D_N$ follows from $K(T_v f)-K(f)=C(f)-C(T_v f)$.
This is the [connected scalar identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_schedule_translations_dec26.md)
applied to the whole reference. The last formula
is used **unchanged** for either start, for
every component and correction sector, and for
every additional observation $Y$. If a list
is supplied on lifted charts, polarize (1)
in the local frame at each coincidence and
transport its slots. On overlaps the equality
follows from the simultaneous diagram and
component equivariance of the reference and the
trivial action of central relifts. In particular
an odd test slot is not made a periodic scalar
when it is part of an even word. Only the whole
diagonal has the product transition. The
construction does not take $\log Z_Y$.

For the bounds use $P_N K-K$. It involves only
the finitely many sublists at the specified
degree, each position exactly once per product.
Use the seminorms of [the joint limit](source_limit.md)
on the enlarged box with $[0,a_0]^4$ added.
The translation family of a fixed test is
compact there in the required derivative norm.
A finite net and multilinear telescoping give
uniform convergence on this family, first at
fixed side, then as the sides increase. Thus
$P_N K$ tends first to the ordinary integral of
the limiting translated $K$ over that box of
translations divided by $a_0^4$, then to the
corresponding four-space expression. Use the
same proof on translated unit boxes with the
uniform estimate of [the tiles](tiled_jets.md).
The Taylor coefficients of $e^{D_N}$ and their
limits obey the same type of product estimate.
Joint test extension uses the same Fourier
summation. At each degree the correction on
a sublist is supported on its diagonal, with
the original derivative orders, because
$C-P_N C$ has exactly this property before
the limit. It annihilates all tests with those
diagonal jets zero. This verifies locality even
when the separate numerical constants diverge.
Singleton means are included by (1).

## Moving the actual cuts and representatives

On the physical starting polynomial replace
$C$ by $P_N C$. This is exactly invariant under
the microscopic translation group. On the
cover of a nonidentity component tuple move the
seams, correction representative and component
frame together. To check the change, pull the
flat component data through a translated fundamental
box by parallel transport. The translated cochain
represents the same class with the transported
base frame. Indeed the chain between a cell and
its translate by one unit is the corresponding
prism. Its boundary is the difference of those
two cells minus the prisms over its oriented
boundary. Evaluation of a closed correction on
that identity is its coboundary change on the
end faces. This works on the lifted component
cellulation by equivariance. Equivalently in
the original group change the interior frames
along the swept strip, with the multiplication
defect of the chosen representatives in the
lifted links. The correction changes by the
associated one-cochain, exactly the relift in
[the component law](index.md). Keep that
one-cochain also on all measurement arguments.
No untwisted frame around a nontrivial return
is required. On a compact observation patch
and a fixed translate the seam can be put
off their swept region at all sufficiently
large sides. The based frame may be transported
without averaging the individual factors.
For noninvariant components this is covariance
of the paired test and frame.

Approximate any fixed translation by microscopic
ones and use the derivative bounds on an enlarged
box. This gives exact translation invariance
of the physical distributions on four-space
and the compatible torus translation law on
sections. The common result for the other
birth follows from (1) of [the joint limit](source_limit.md).
No microscopic translation law for an individual
auxiliary retained kernel was assumed.
