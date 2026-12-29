# Adjoint matter for every compact simple Lie algebra

Here is a way to use the [volume recursion](sqcd_power.md) with no list of stabilizers. It treats all five exceptional algebras as well as the classical ones. Write $\mathfrak g$ for a compact simple Lie algebra, $d=\dim\mathfrak g$, and $E$ for one of the following complex modules.

1. One copy of $\mathfrak g_{\mathbb C}$.
2. Two copies of $\mathfrak g_{\mathbb C}$.
3. Three copies of $\mathfrak g_{\mathbb C}$ plus any unitary module $R$ **without fixed vectors**. This includes any number of adjoints from three on.

For the lattice statements take these as modules of a compact group with this Lie algebra, with each indicated adjoint the actual group adjoint, with a real form as in [Regulator](regulator.md), and with $R$ also a group module. Finite covers, central quotients where the representations descend and disconnected extensions satisfying these conditions are allowed. The scalar potential here has a D-term and **zero superpotential**. In particular the three-adjoint statement does not impose the F-terms of extended $\mathcal N=4$ gauge theory.

Let $n=\dim_\mathbb C E$, $E_*=2n-6d$. Then
$$
    \boxed{\quad e=\max(0,E_*),\qquad l={\bf1}_{E_*=0}.\quad}        \tag{1}
$$
In models 1 and 2 every nontrivial shell score is strictly negative. In model 3 every commuting score is strictly below $E_*$. At a nonzero matter point of the zero set, with a positive-dimensional stabilizer, the residual pair **after removing its free variables** has strictly positive power and no logarithm. Fully broken points occur in model 3. For the signed integral [Power (9), (13)](sqcd_power.md) and the strict concentration on $\mathcal O$ in its section 6 hold with (1).

## 1. Keeping one adjoint in reserve

Write $E=\mathfrak g_{\mathbb C}\oplus F$ with $F$ zero, one adjoint or $2\mathfrak g_{\mathbb C}\oplus R$. Follow a branch of the recursion, choosing one shell at a time until reaching a stop. A stop means using the inner-ball lower bound $(0,0)$ on a reduced pair. To compute the **power**, take the maximum over all such branches. To compute logarithms it matters where a reduced shell ties this inner bound.

At a matter step from an algebra $\mathfrak j$ to its stabilizer $\mathfrak h$, the presentation
$$
      \mathfrak j_{\mathbb C}\oplus F'\quad\text{becomes}\quad
      \mathfrak h_{\mathbb C}\oplus F'|_{\mathfrak h}.
$$
Indeed the complex orbit subtracts exactly $(\mathfrak j/\mathfrak h)_{\mathbb C}$ from the adjoint summand in the representation ring. Orthogonal complete reducibility and a unitary intertwiner suffice, because the moment is determined by the action and Hermitian metric. The assertion is an isomorphism of modules and need not be the original splitting of coordinates. In a commuting step to the centralizer $\mathfrak k$ the new presentation is $\mathfrak k_{\mathbb C}\oplus F'_0$ where $F'_0$ is the kernel on $F'$.

For each intermediate presentation define its reference exponent $E_{\rm ref}=2\dim_\mathbb C F'-4\dim\mathfrak j$. Call the score power minus that number the excess. The accounting is as follows.

* A matter step propagates the residual excess unchanged. The reference increases by $4b$ and the score subtracts $4b$.
* A commuting step loses $4(\dim F'-\dim F'_0)$ from the residual excess, by substitution in [Power (2)](sqcd_power.md#1-a-recursive-volume-rule).
* A removed ineffective central space of dimension $a$ increases the propagated excess by $10a$. There are $4a$ free real gauge coordinates and $a$ free complex adjoint singlets, and the smaller reference increases by $4a$.
* Free matter can be kept formally and ignored when selecting a shell. Its twice-complex-dimension contribution is the same in the power and the reference. At a stop with effective center, put $h=\dim\mathfrak h$, $t=\dim Z(\mathfrak h)$ and $F'_{\rm mov}=(F'^{\,\mathfrak h})^\perp$. The stop has excess
$$
                  4h+2t-2\dim_\mathbb C F'_{\rm mov}.                \tag{2}
$$

The same accounting works with a first fixed-space step from the **four commuting group holonomies**, using the score in (13) of Power. Their adjoint fixed algebra is used instead of the centralizer of four infinitesimal elements.

We may always take the decreasing algebras as subalgebras of the original $\mathfrak g$. At an ineffective center removal take the orthogonal ideal complement. Each later commuting quadruple commutes with every earlier one, and is fixed by the initial holonomies if present. Write $\mathfrak k$ for the simultaneous fixed algebra in the **original** $\mathfrak g$ of all commuting steps, $q=d-\dim\mathfrak k$, and $a$ for the total dimension of removed ineffective central spaces. The latter spaces form a direct sum of commuting subspaces, perpendicular to the terminal $\mathfrak h$ and commuting with it. The terminal $F'$ is the simultaneous fixed module in $F$, restricted to $\mathfrak h$. One may maintain this identification after each matter step by the unitary isomorphism just proved. Formal free summands of $F'$ remain fixed under all later steps. This explains why the losses from commuting steps telescope.

## 2. Strict bounds on whole branches

A real abelian subalgebra of dimension $j$ acting faithfully by skew operators on a real space needs dimension at least $2j$ there, by simultaneous decomposition into rotation planes. We use this fact several times.

**One adjoint.** Here $F=0$. At the stop $t=0$ after removing all ineffective central directions. Their sum of dimension $a$ acts faithfully on the complement of itself and the terminal algebra in $\mathfrak g$, since $\mathfrak g$ is centerless. Hence $d-h-a\ge2a$. The entire score is
$$
                       -4d+10a+4h .
$$
It is strictly negative for $a>0$, and also for $a=0$ and $h<d$. Every nontrivial first step makes the algebra smaller, including any group tuple outside the kernel of the adjoint. This proves the assertion. One can alternatively view the homogeneous potential, up to metric factors, as the six-matrix commutator potential.

**At least two adjoints.** There is now at least one copy of $\mathfrak k_{\mathbb C}$ in the terminal $F'$. Each removed ineffective center kills the surviving copy and belongs to $\mathfrak k$, hence is central there. Let $t_0=\dim(Z(\mathfrak h)\cap Z(\mathfrak k))$. The sum of the removed centers and this intersection is in $Z(\mathfrak k)$, and acts faithfully on $\mathfrak k^\perp$ in the original algebra. Thus
$$
                    2(a+t_0)\le q,\qquad h+a\le d-q .               \tag{3}
$$
Also
$$
                    \dim[\mathfrak h,\mathfrak k]\ge h-t+2(t-t_0).
                                                                        \tag{4}
$$
Indeed the first summand counts the derived algebra of $\mathfrak h$. The center modulo the intersection acts faithfully on $\mathfrak k\ominus\mathfrak h$, giving the second count in an orthogonal subspace. The left side equals the moving dimension of one copy of $\mathfrak k_{\mathbb C}$.

For **two** adjoints, $F'=\mathfrak k_{\mathbb C}$, so effectiveness gives $t_0=0$. The stop excess is at most $2h$ by (2) and (4). The full power of the branch therefore satisfies
$$
       -2d-4q+10a+2h\ \le\ -6q+8a\ \le\ -2q                         \tag{5}
$$
as an upper bound, and the first expression is strictly negative even at $q=0$ if $h<d$. A nontrivial branch always has one of these losses.

For **three plus $R$**, let $u$ be the dimension lost on the $R$ part through the commuting steps. By (4) the stop excess is at most $8t_0-2t$. Thus the entire branch has excess at most
$$
                 -8q-4u+10a+8t_0-2t\le-3q-4u .                     \tag{6}
$$
This is strictly negative for any commuting step reducing the ambient fixed algebra or module. Any nonzero algebra quadruple does so by simplicity, including after a matter step. An initial group tuple outside the common kernel does so as well.

## 3. The tie and the regular set

Suppose $q=u=0$ in model 3. Then $\mathfrak k=\mathfrak g$, $a=t_0=0$ and at any intermediate $\mathfrak h$ the residual $F'$ still includes two full copies of $\mathfrak g_{\mathbb C}$. If $0<h<d$, the stop inequality is **strict**. For $t>0$ use (6). For $t=0$ equality in (4) would imply $[\mathfrak h,\mathfrak g\ominus\mathfrak h]=0$, making the nonzero proper $\mathfrak h$ an ideal. In particular after removing free matter the residual reference exponent is positive. Indeed its negative is exactly (2).

Two real elements generate a compact simple algebra in the following sense sufficient here. Choose a regular Cartan element and a real element with nonzero projection on every simple-root plane. Their common centralizer lies in the Cartan and is killed by every simple root, hence vanishes. Use these as two real adjoint scalars. Each has zero moment, and the total stabilizer algebra vanishes. This gives the score $E_*$ on the original pair. At a residual $\mathfrak h$ with no previous commuting step one can use the same two real elements in $F'$ and project out $\mathfrak h$-fixed vectors. Their moments still vanish and they still have zero common stabilizer algebra. Thus the upper bound is attained there too. Only the top stop can tie the maximizing shell, and it ties exactly when $R=0$. This proves the logarithm statement and the residual assertion.

Finally the strict inequality for a nontrivial group step is exactly the power gain in (13) of Power. The proof of concentration there now applies. In particular the theorem for adjoint matter keeps **all** flat holonomies invisible to the adjoint and to any other matter. There is no requirement that an arbitrary flat tuple in a nonsimply connected group lift to commuting elements of its simply connected cover.

## 4. A sufficient many-flavor theorem for any compact group

The accounting also works when $E$ has **no** adjoint summand. Here are useful conditions that avoid computing any stabilizers. Let $G$ be compact of positive dimension $d$ and $E$ a complexified real module with no infinitesimal fixed vectors. Let $n\ge3d$ and assume there exists a moment zero with zero stabilizer algebra. Assume
$$
 \begin{aligned}
  \operatorname{rank}_{\mathbb C}(dW(X))&\ge 3d
                           &&(0\ne X\in\mathfrak g),\\
  \operatorname{rank}_{\mathbb C}(1-W(x))&>5d/2
                           &&(x\in G,\ W(x)\ne1).
 \end{aligned}                                                        \tag{7}
$$
Then (1) holds, including strict commuting and group bounds, and the residual positive-power assertion of model 3. In particular for $n>3d$ this will give the same integral on the regular D-flat cone for products, abelian groups and general matter satisfying these hypotheses. The bounds are sufficient and intentionally nonoptimal.

An automatic example on **every** such group is $E=(W_{\mathbb C})^{\oplus m}$ with $W$ real orthogonal, infinitesimally faithful and without infinitesimal fixed vectors. Take $m\ge\lceil3d/2\rceil$ if the image preserves orientation, or $m>5d/2$ in general. A nonzero infinitesimal generator moves at least a real two-plane, and so does any nonidentity orientation-preserving orthogonal matrix. The hypotheses on a fully broken point follow by choosing at most $d$ real vectors, each reducing the common stabilizer algebra until it vanishes. Their moments vanish since the generators are skew. Such an input $W$ exists, by taking a faithful unitary representation as a real one and removing the infinitesimal fixed part. These statements allow a finite ineffective subgroup. For connected groups even the smaller bound thus applies to copies of the realification of a charged faithful unitary representation without singlets.

*Proof.* Use the virtual difference $F=E-\mathfrak g_{\mathbb C}$ in the representation ring. Fixed spaces under a subgroup and restrictions to a smaller subgroup are additive, so the stated evolution under matter and commuting steps holds virtually. For accounting keep the actual matter, including fixed vectors. Deleting an ineffective center of dimension $a_i$ adds $a_i$ trivial dimensions to this virtual difference on the smaller algebra. They have zero loss in every later commuting step. Indeed the deleted center is trivial under the remaining connected infinitesimal action and any group step is at the start. The excess change is still $10a_i$, now directly from $4a_i$ free gauge coordinates and the increase by $6a_i$ of $2n'-6\dim\mathfrak j$ on the unchanged matter. In particular the loss on virtual $F$ telescopes even when an orbit subtraction is represented by a genuine smaller slice far from an adjoint module.

Let $L$ be the loss on the original matter under the cumulative commuting steps. We have $a+h\le d-q$. The stop excess (2) on an actual module is $6h-2n_{\rm mov}'$ with $n_{\rm mov}'$ its moving complex dimension. Thus the full excess is at most
$$
           -4(L-q)+10a+6h\le -4L+10d-6q .                           \tag{8}
$$
If any commuting or nontrivial group step has occurred this is strictly negative by (7). A group element acting trivially on the matter acts trivially on the adjoint too, by equivariance and injectivity of $dW$. A nonzero commuting infinitesimal generator loses at least $3d$ dimensions, even if previous matter steps removed actual coordinates, because $L$ counts the **original** simultaneous kernel.

With no such step, at a remaining nonzero algebra $\mathfrak h$ reached by matter steps, the total number of orbit columns removed is $d-h$. For every nonzero $X\in\mathfrak h$ the moving dimension retained is at least $3d-(d-h)=2d+h$. In particular no ineffective center can be the first to be deleted. For $h<d$ this bound exceeds $3h$. Hence the stop is strictly below the reference there, including after removing all free matter. The same holds at the top unless $n=3d$. The fully broken point gives a shell attaining the reference at the top. At every proper, positive-dimensional, noncommuting residual reached by matter steps alone the reduced reference is strictly positive. If there is no fully broken point on that residual slice one must still justify attainment. To see it, take any such residual module. For each unit $X\in\mathfrak h$ its fixed space has real codimension at least $2(2d+h)$. The residual presentation is the complexification of a real representation, since at each matter step one subtracts the complexification of a real orbit module. Equivalently, the virtual real presentation gives the requisite multiplicity conditions on the complex constituents. One can also use the direct real argument below. On a real form the union of the fixed spaces over the unit sphere has measure zero, since $2d+h>h-1$. To see this locally, retain a nonvanishing $(2d+h)$-minor of the infinitesimal action and solve that many equations for that many coordinates. The resulting images have strictly smaller dimension even with the $h-1$ sphere parameters. A real vector outside this union has vanishing moment and zero stabilizer algebra. Projecting off the fixed subspace preserves these facts. Its shell attains the residual reference. This proves the assertion.

For clarity on the real form, all residual algebras in this paragraph can be represented by compact connected stabilizer groups. If $E_1$ is the complexification of a real module and an orbit module $T_{\mathbb C}$ embeds as a complex subrepresentation, an injective equivariant complex matrix can be written $M+iN$ with $M,N$ real intertwiners. A full-rank minor of $M+xN$ is nonzero at $x=i$ and hence also at some real $x$. The orthogonal complement to the resulting real copy of $T$ complexifies to a module isomorphic to the desired complement by complete reducibility. Polar decomposition makes the isomorphism unitary. This argument does not ask the point defining the slice to be real.
