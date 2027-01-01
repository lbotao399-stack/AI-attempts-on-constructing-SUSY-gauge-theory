# Local Spin(4) action from the two supercurrent shells

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We use [Physical brackets](physical-brackets.md)
on the massless four-AP sequence with coefficient $a>0$.
All local identities are on **separated** fields, with the
unit included. We construct a continuous action on these
finite field cuts before any application of a Ward identity
at infinity for angular momentum. The local action suffices
to decompose the supercharge complex by left weight. A
claim of invariance of the state under this action would
need the corresponding global identity.

## 1. Low tensor tests

Use the notation of Physical brackets. We need a short
rank argument in which the tensor under test can carry
additional fixed indices. In particular a restriction to
rotation-invariant couplings for that tensor would give
the wrong dimension.

Consider the free weight-four $P$-even field space.
It consists of the symmetric product of two curvatures
and the two products of $X_+$ and $X_-$ with one
derivative, on either letter. They have dimensions 21
and 24 respectively. Symmetric **arrays** with these
entries and zero divergence have dimensions one and
seven respectively. Without a covariance requirement,
conserved vector arrays at $7/2$ have dimension four.

Here are finite rank certificates. Label a single jet
by its type, derivative order $n$, and the numbers of
ones on each set of symmetric spin indices, numbering
the two values zero and one. The lengths of the two
index strings are $(n,n)$ plus $(1,0),(0,1),(2,0),(0,2)$
for $X_+,X_-,F^+,F^-$. This is the on-shell jet
basis of [Rotation detectors](rotation-detectors.md).
Use unnormalized symmetric components. A lower derivative
$i=(b,c)$ increases the order and adds $b,c$ to the
two counts. A raised derivative uses $(1-b,1-c)$
with sign $(-1)^{b+c}$ up to a common factor.
For a vector column indexed by $i$ apply this last
operation to each letter and add the two terms. For
a symmetric column indexed by $\{i,j\}$ put that
derivative in row $j$ and the exchanged one in row
$i$, keeping only one term when $i=j$. Sort curvature
pairs and keep the order of the opposite spinors.
Thus every entry is an integer.

| matrix | columns | rank modulo 101 |
|---|---:|---:|
| vector, curvature times spinor | 96 | 92 |
| symmetric array, two curvatures | 210 | 209 |
| symmetric array, opposite spinors | 240 | 233 |

The [elimination](test_np_rotation_rows.py) includes two
additional primes. These lower bounds on rank over the
complex numbers give the upper bounds stated above.
The four free currents and the two free stress tensors
$T^F,T^X$ give four, one and one independent solutions,
respectively. Use the free normalizations in
[Local algebra §§4,8,11](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md):
$T^F$ and $T^X$ have translation flux on the respective
letter and their sum has the ordinary rotation moment
on both. The free supercurrents have nonzero flux by
[Physical charges (3)](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md).
There are six further solutions in the last row. Let
$R_\mu$ denote the mixed axial vector in free coordinates,
$\partial\cdot R=0$ there. For a skew matrix $D$ put
\[
     S(D)_{\mu\nu}
       =D_{\mu\lambda}\partial_\lambda R_\nu
                    +D_{\nu\lambda}\partial_\lambda R_\mu .         \tag{1}
\]
They are symmetric and conserved. Their translation
flux is zero. For the second term of (1) this uses
$R_\mu(\partial_\mu\partial_\lambda f)=0$ on a shell,
since $\partial_\lambda f$ is supported away from
the insertions. Their moment with multiplier
$x_\rho\delta_{\nu\sigma}-x_\sigma\delta_{\nu\rho}$ is
\[
                   -2D_{\sigma\rho}\,R_\mu(\partial_\mu f).         \tag{2}
\]
Indeed move $\partial_\lambda$ onto $x_\rho\partial_\mu f$.
The first term contributes $-D_{\mu\rho}R_\sigma(\partial_\mu f)$.
For the second use conservation with profile
$x_\rho\partial_\lambda f$. It contributes
$-D_{\sigma\rho} R_\mu(\partial_\mu f)
   +D_{\sigma\lambda}R_\rho(\partial_\lambda f)$.
The terms not proportional to the axial flux cancel on
antisymmetrizing. The axial flux on $B_+$ gives a nonzero
multiple of $B_+$, since the single Weyl contractions
on its two identical-chirality letters give the same
nonzero charge. Equivalently use the delta identity
for $G$ in Physical brackets §2 on each letter, with
no derivative. Thus (2) detects all six, independently
of $T^X$ which is already detected by the translation
flux. This proves the exact dimensions. In particular
**zero translation flux alone leaves six directions**.

We will use the following consequence on the physical
spaces. A symmetric $P$-even conserved array through
weight four with zero translation flux on all separated
fields and vanishing moments on the two masses is a
constant. Remove its mean. Otherwise transform by
$I_j^{-1}$ and normalize the whole remaining array by
its norm. In a limit we have a nonzero free conserved
array obeying both zero flux tests on the indicated
free inputs by scaled separated measurements. For
translation there is one common derivative prefactor
and for the moments it cancels against the position.
The only lower nonconstant $P$-even entries are the
two masses. Their gradients are independent, so no
array of these is conserved. At weight four the
translation test against $B_+$ and a curvature square
kills both stress coefficients. The moment test
then kills (1) by (2), giving a contradiction.
Similarly, on the physical space every conserved
vector current of weight through $7/2$ in the odd
parity lies in the four-dimensional span of $J,\bar J$.
For this last assertion take limits of **subspaces**
in the Grassmannian, which cannot increase the free
kernel dimension. The four independent currents exist
by Physical brackets (3)–(4) and the distinct spin
components.

## 2. Constructing the tensor on the physical cut

Let $T_{\mu\nu}$ be defined by
$\bar q_{\dot\beta}J_{\mu\alpha}=a t^\nu_{\alpha\dot\beta}
T_{\mu\nu}$. It is centered by [Plane tests (5)](plane-tests.md),
conserved in the first index, and has translation flux
on all physical cuts by [Local flux (9)](flux-collapse.md)
and Physical brackets. It is equivariant under the
proper signed spin group $H$.

Write $l=A-1$, $r=B-1$ as in Physical brackets (6),
$f=l+r$ for the two-form character. The weight-four
even fields with positive $P$ have character
\[
       m=2+f+3lr+(A^2-3A+1)+(B^2-3B+1).
\]
Indeed the two equal-chirality curvature squares give
the scalar and spin-two summands, the mixed one gives
one $lr$, and the two differentiated opposite spinor
pairs give $f+2lr$. The lower fields with $P$ positive
are scalars. The signed averages of
$f m,f(1+lr),f,l^2,r^2,lr$ are $2,0,0,1,1,0$,
respectively, by the enumeration of Physical brackets
§2. Thus an equivariant antisymmetric part is in the
span of the curl of the physical neutral vector $R$
and its dual. These two are independent because in the
scaled limit the differentiated neutral vector has
both nonzero curl projections. For instance the
self-dual projection contains
$(\partial_{(\alpha|\dot d|} X_{\beta)})X^{\dot d}$
and the other projection the exchanged term. The
neutral vector space is a single $H$ copy, so after
one common scalar change it has precisely this limit.

Subtract the unique combination of
\[
   C^1_{\mu\nu}=\partial_\nu R_\mu-\delta_{\mu\nu}\partial\cdot R,
       \qquad C^3_{\mu\nu}=\epsilon_{\mu\nu\rho\lambda}
                                             \partial_\rho R_\lambda
\]
that makes the tensor symmetric. Both are divergences
of tensors antisymmetric in the differentiation index
and the current index. Their translation flux is zero
without using an axial conservation law. This gives
the centered, conserved physical $\Theta_{\mu\nu}$.
It has precisely the translation flux of $T$.

In the moving coordinates $I_j^{-1}\Theta$ is bounded
and tends to $T^F+T^X$. In fact an unbounded sequence
could be divided by its own norm. Its unit limit would
be symmetric, conserved, $H$-equivariant and have zero
translation flux. In the scaled test the factors
$a_j^{-1}$ of the shell derivative and of the derivative
on the field agree. Thus §1 leaves only $S(D)$.
Equivariance would give an invariant skew $D$ since
the map (1) is natural and injective. No such nonzero
$D$ exists by the average of $f$. This proves boundedness.
For a bounded limit subtract the two free stress tensors
and repeat the argument. The subtraction has zero
translation flux since the free tensors act by derivatives
on their respective letters and hence by the total
derivative on their products. This proves the asserted
limit without an anomalous trace normalization.

## 3. Local angular operators

For an antisymmetric real matrix $A$ use
$X_A=(Ax)\cdot\partial$. Write $p_v$ for the translation
flux of $\Theta_{\mu\nu}v_\nu$ and $M_A$ for the flux of
$\Theta_{\mu\nu}(Ax)_\nu$. The latter is conserved on
separated tests by symmetry. We use the action convention
\[
   M_A O(V;g)=O(\Sigma_A V;g)-O(V;X_Ag).                           \tag{3}
\]
Here and below this is an equality inside arbitrary
separated measurements with the cutoff one near this
field and zero near the others. The second term has
the indicated sign because $\operatorname{div}(Ax)=0$.
We verify that $\Sigma_A$ exists on every cut, preserves
it, and satisfies
\[
                    I_j^{-1}\Sigma_A I_j\longrightarrow
                                       \Sigma_A^{\,0}              \tag{4}
\]
for the ordinary free spin generators on all Wick jets.
The scalar part is retained when solving for the field.

First the sum of the left side of (3) and $O(V;X_A g)$
is covariant under translations, because the constant
term from shifting $Ax$ pairs with the exact translation
flux. Its mean therefore contributes only a multiple
of the unit. For its centered part use Local flux §4
with cutoff $\phi_o$ around each piece of $g$ of shape
$\chi((x-o)/a_j)$, integrating over $o$. Remove the
constant $Ao$ by translation flux on that piece.
The remaining explicit profile term has integral
\[
  g(x)\int(Ay)\cdot\nabla\chi(y)\,dy+
      a_j\int\chi(y)(Ay)\cdot\nabla g(x)\,dy .
\]
The first vanishes by the trace condition, the second
is $O(a_j)$ in fixed seminorms. The remaining shell is
$\Theta_{\mu\nu}$ on $(Ay)_\nu\partial_\mu\phi(y)$
in mesh coordinates. Its cost in Local flux (6) is
$C M^{1/100}$ for $M=M_{0,j}$, since the tensor has
weight at most four. For an input of positive weight
through $b$ the other factor costs $C M^{b-4+1/100}$.
Apply the whole-cluster replacement Local flux (3)
with $u=b$. The error after multiplying by the center
count is bounded by
\[
            C X_j^C M^{4+b-4+2/100-b-1+3/200}.
\]
Taylor expansion and conversion back as in Local flux
(7)–(8) give the coefficient bound
$C X_j^C M^{b-v-|\lambda|+3/100}$ on weight $v$
with final profile derivative $\lambda$. Thus all
terms above the cut drop out in the limit and finite
separation gives (3). The unit is killed by conservation.
No positivity of the angular moment is needed.

For (4) use (3) on separated tests shrunk about the
origin, with an $I_j$ input. The scaled orbital term
is unchanged, and the moment uses $I_j^{-1}\Theta$
without a mesh factor. Its limit from §2 therefore
gives the ordinary free rotation on a single letter.
On any Wick jet only single contractions of the
quadratic tensor into that jet matter. A double
contraction has negative radial degree after including
the surface volume and moment, and independence of
the radius forces its flux to vanish. Differentiating
the insertion gives the orbital derivative rule,
so the free moment acts with spin also on derivative
indices. Testing the output by a finite separating
system including the empty word proves (4), by the
bounded left inverses of Thin frame (2). In particular
$\Sigma_A$ vanishes on both physical mass scalars:
a map from skew $A$ to scalar outputs is excluded
by $H$, and $P$ excludes the neutral vector.

## 4. Closing the algebra of moments

On point insertions (3) reads $M_A O=X_A O+\Sigma_A O$,
where $\Sigma_A O$ denotes the field with transformed
label. Differentiation of the entire identity gives
\[
               [M_A,p_v]=p_{Av},\qquad
   \Sigma_A(\partial_v O)=\partial_v(\Sigma_A O)+\partial_{Av}O .
                                                                    \tag{5}
\]
Indeed $M_A$ applied to a differentiated field is the
derivative of its local action with the outer shell held
fixed, whereas $p_v$ on a field with an explicit multiplier
acts on the field only.

Set
\[
     K^A_{\mu\nu}=\Sigma_A\Theta_{\mu\nu}
                   +A_{\mu\lambda}\Theta_{\lambda\nu}
                   +A_{\nu\lambda}\Theta_{\mu\lambda}.
\]
This array is symmetric and conserved, by differentiating
$M_A\Theta=X_A\Theta+\Sigma_A\Theta$ and using the
derivative of $Ax$. It is $P$-even. For a constant or
rotational vector field $Y(x)$ write $F_T(Y)$ for the
shell of $T_{\mu\nu}Y_\nu$. Nested shells give
\[
   [M_A,F_\Theta(Y)]
       =F_\Theta(AY-X_A Y)+F_{K^A}(Y).                             \tag{6}
\]
In detail, replace the moment on an annulus surrounding
the $Y$ shell by outer minus inner moments. Its action
on the tensor is given by (3), keeping the explicit
$Y$ in the smearing. Moving $X_A$ to the smearing
produces $-X_A Y$, a term with
$\partial_\mu(X_A f)$ which integrates to zero by
conservation of the $Y$ current, and
$A_{\lambda\mu}\partial_\lambda f$. The last cancels
the rotation on the current index, leaving $AY$
on the second index. This proves (6).

For constant $Y$ use (5). The translation flux of
$K^A$ is zero. For $Y(x)=Bx$ the first term is
$M_{[A,B]}$. On either mass the left side is also
$M_{[A,B]}$: by §3 the spin term is absent there,
and $X_B X_A-X_A X_B=X_{[A,B]}$ in this action on
fields. Thus every moment of $K^A$ vanishes on the
masses. By §1 it is a constant. Even that constant
is zero since the signed average of $f(1+lr)$ is
zero. We conclude
\[
            [M_A,M_B]=M_{[A,B]},\qquad
            [\Sigma_A,\Sigma_B]=\Sigma_{[A,B]}.                     \tag{7}
\]
The second equation follows on subtracting the orbital
terms in (3). The argument holds in the unit-extended
space, so no scalar cocycle is left.

## 5. Spin of the charge and compatible coordinates

For fixed $A,\alpha$ the vector
$\Sigma_A J_{\mu\alpha}+A_{\mu\lambda}J_{\lambda\alpha}$
is conserved by the first-index calculation of §4. It
is odd through $7/2$, hence lies in the four-current
space of §1. By $P$ it uses just $J$. The coefficients
are the ordinary spin matrices on the charge index.
Indeed take the scaled limit in (4) on the current
divided by its common magnitude and phase from Physical
brackets (4). All terms transform by the same factor
and the two free components are independent. The
vector-index term cancels the free vector rotation,
so the remaining coefficients are exactly the free
spinor ones. Apply (6) with only the current index
and a constant multiplier to get
\[
       [M_A,q_\alpha]=[\Sigma_A,q_\alpha]
                               =(\mathsf S_A q)_\alpha              \tag{8}
\]
where $\mathsf S_A$ is the generator on the charge
label with the action convention of (3). Likewise
the opposite chirality uses the other Weyl spin.
No equation about a gamma trace was assumed.

By (7) the six matrices integrate on each finite cut to
a representation $D$ of the simply connected compact
group $\operatorname{Spin}(4)$. They are compatible by
uniqueness of the local action. The representation
matrices in $I_j$ coordinates converge uniformly to $D^0$
by (4). For instance express every group element as
an exponential from a fixed bounded set in the Lie
algebra using the two unit quaternion factors. On the
proper signed spin subgroup the result equals the
actual lattice action. Indeed those finite symmetries
conjugate $\Sigma_A$ to $\Sigma_{g A g^{-1}}$ by the
tensor definition and the uniqueness of (3). Thus
$D(g)^{-1}H(g)$, writing $H(g)$ for the lattice action,
commutes with $D$, has finite order and in moving
coordinates tends to the identity. The spectrum is
fixed, so every eigenvalue is one, and finite order
implies the identity.

Let $\widehat D_j=I_j^{-1}D I_j$ on the free cut.
With unit Haar measure put
\[
       L_j=\int \widehat D_j(g)D^0(g)^{-1}\,dg,\qquad
                         \widehat I_j=I_j L_j .                     \tag{9}
\]
The integrand tends uniformly to the identity, so
$\|L_j-1\|\to0$ and $\|L_j^{-1}\|\le2$ eventually
on any fixed cut. By invariance of the measure
$\widehat D_j(g)L_j=L_jD^0(g)$. Both matrices and
their inverses respect inclusions of smaller cuts
and the weight filtration. They preserve the unit.
Consequently (9) gives actual spin coordinates with
a controlled additional change on the rescaled
physical fields. The construction descends modulo
the unit as well.

In particular, for a chosen spin component of left
weight $-1/2$, (8) and the local field bound show
that $q$ preserves the filtration by $\beta=w+n$,
where $n$ is left weight. Each fixed bound is finite:
on a free letter with derivatives the bound on spin
gives $|n|\le w/2$, and it adds on products. The
equivariant filtered isomorphism gives the same bound
on the physical side. Thus the free contraction and
perturbed pair elimination can be performed on genuine
finite cuts. This result supplies spin and filtration
data. Identifying the charge-preserving differential
after that elimination is an additional problem.
