# Entropy loss for a product of two rotations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
This supplies a group estimate for the free lines in
[stopped entropy (4)](overlap_thermal_probe_entropy_dec24.md)
at **45db0d93d95783527c1919c5890e9f970194f474**.
It uses only the connected compact group $\mathrm{SU}(2)$
and its probability Haar measure $dg$.

## 1. Three conditional informations

Let $X,Y$ have a joint density with finite divergence against
$dg\otimes dg$ and let $Z=XY$ in this order. Denote their
marginal probabilities by $\mu_X,\mu_Y,\mu_Z$. For a group
variable $U$ put $D_U=D_{\rm KL}(\mu_U\Vert dg)$.
For two variables $I(U:U')$ denotes mutual information.
With variation distance equal to the supremum over events,
$$
 \boxed{\displaystyle
 \|\mu_Z-dg\|_{\rm TV}^2
     \le C\left(\frac{D_X+D_Y}{2}-D_Z+2I(X:Y)\right).}              \tag{1}
$$
All factors need not be independent. The same holds with
$Z=XgY$ for any fixed $g$, by right translating $X$.
Every term can first be computed at a common conditioning
value and then averaged.

In fact both $(X,Y)\mapsto(X,Z)$ and $(X,Y)\mapsto(Y,Z)$
preserve product Haar, so all quantities are finite and
$$
 \begin{aligned}
 D_X+D_Y+I(X:Y)&=D_X+D_Z+I(X:Z)\\
               &=D_Y+D_Z+I(Y:Z).
 \end{aligned}
$$
The bracket on the right of (1) is therefore
$I(X:Y)+(I(X:Z)+I(Y:Z))/2$. In the other direction, a
small entropy **increase** of the product alone would not
exclude dependence of the two factors.

## 2. Almost invariant translations

Use $x\mu$ and $\mu y$ for the translates by left and right
multiplication. Set
$$
       e^2=I(X:Y)+I(X:Z)+I(Y:Z).
$$
By Pinsker's inequality and Cauchy–Schwarz,
$$
 \int\|x\mu_Y-\mu_Z\|_{\rm TV}\,d\mu_X(x)\le\sqrt2\,e,\qquad
 \int\|\mu_X y-\mu_Z\|_{\rm TV}\,d\mu_Y(y)\le\sqrt2\,e.              \tag{2}
$$
For the first inequality insert the law of $Z$ given $X=x$,
which is the left translate of the law of $Y$ given $X=x$.
For the second condition on $Y=y$.

Take $\epsilon=32 e$, first for $0<\epsilon<1/100$.
For $A=\{x:\|x\mu_Y-\mu_Z\|_{\rm TV}\le\epsilon\}$
we have $\mu_X(A)\ge 15/16$. Choose $x_0\in A$ and $y_0$
with $\|\mu_X y_0-\mu_Z\|_{\rm TV}\le\epsilon$.
Then $\mu_Z(A y_0)\ge15/16-\epsilon$.
The function
$$
                \Delta(g)=\|g\mu_Z-\mu_Z\|_{\rm TV}
$$
is continuous by translation continuity in $L^1(dg)$,
using continuous approximants. It vanishes at the identity,
is invariant under inversion and is subadditive under
multiplication. Equation (2) and the choice of $A$ give
$\Delta(x x_0^{-1})\le2\epsilon$ for every $x\in A$.

If $\Delta(g)=5\epsilon$, the sets $A y_0$ and $g A y_0$
are disjoint. An intersection would give $g=x x'^{-1}$
with $x,x'\in A$, hence $\Delta(g)\le4\epsilon$.
But their $\mu_Z$ masses are at least $15/16-\epsilon$
and $15/16-6\epsilon$. This contradicts total mass one.
Connectedness now gives $\Delta(g)<5\epsilon$ everywhere.
Averaging $g\mu_Z$ in Haar yields
$\|\mu_Z-dg\|_{\rm TV}\le5\epsilon$.
For $e=0$ use any sufficiently small $\epsilon>0$ and
take the limit. For $32e\ge1/100$ use the bound one
with a larger fixed constant. This proves (1).
In particular no uniform lower bound on the angular density
or the width of its support is needed.

## 3. A binary product

Multiply $2^k$ rotations in order, with fixed group elements
between successive rotations. At height $h$ of the binary
tree let $\overline D_h$ and $\overline v_h$ be the arithmetic
means over nodes of the divergence to Haar and squared
variation distance to Haar of their ordered products.
At height zero these are the single rotations.
Let $\overline I_h$ be the mean, over parents of height $h$,
of the mutual information of the two child products.
Assume finite joint divergence from product Haar.
For each $1\le h\le k$, (1) gives
$$
 \overline v_h\le C(\overline D_{h-1}-\overline D_h
                                              +2\overline I_h).
$$
Consequently
$$
 \boxed{\displaystyle
   \sum_{\substack{1\le h\le k\\\mathrm{heights}}}\overline v_h
      \le C\left(\overline D_0+
               2\sum_{\substack{1\le h\le k\\\mathrm{heights}}}
                                  \overline I_h\right).}           \tag{3}
$$
The two child products do not both include the connector
between them. It is the fixed $g$ of (1). The root divergence
is nonnegative. For the adjoint representation the squared
Hilbert–Schmidt norm of each mean is at most $36$ times
the squared variation distance, since the nine entries
are bounded by one and have zero Haar mean.

This sum concerns marginal laws of products at the same
conditioning value. It gives no independence from a further
random observable without an estimate of the change of law.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
