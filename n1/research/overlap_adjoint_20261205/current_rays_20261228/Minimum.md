# All lengths at the first derivative order

Use [the polynomial differential](README.md) over $\mathbb C$ and take color invariants. Let $r\ge1$ count the odd letters and $h\ge0$ the even letters. Set
$$
 D_m=\frac{m(m+3)}{2},\qquad r=D_{d-1}+s,\quad 1\le s\le d+1,\qquad
 c(r)=\sum_{i=1}^{d-1}i(i+1)+ds.
$$
Write $W_i=\operatorname{Sym}^i\mathbb C^2$ for the degree-$i$ derivative representation. Restrict to one fixed unit color and set the even series equal to its constant term in that color. This map $R_0$ kills every boundary.

**Theorem.** At $j=c(r)$ this restriction is an isomorphism from $H^r_h(\delta;j)$ onto
$$
 \begin{cases}
 t^h\left(\prod_{0<|A|<d}x_A\right)\Lambda^s W_d,& r+h\text{ even},\\
 0,&r+h\text{ odd}.
 \end{cases}                                                       \tag{M1}
$$
Here $x_A$ is the odd scalar Taylor coefficient and $t$ the even constant. The product is in a fixed exterior order. The filled layers contribute determinant lines, trivial for derivative $SL_2$. The same proof works for $h$ distinct even series, each used once, replacing $t^h$ by $\prod_i t_i$. Thus in this multilinear version the symmetric group on those labels acts trivially on cohomology.

By [Rays](RAYS.md) the group is zero at lower costs. At equality [the product construction](Pencil.md) gives every displayed word, including in the labeled version. We prove the matching upper bound. All the arguments are at fixed finite degree. No hypothesis on a physical field enters.

## 1. Reading the leading configuration

In the dual chain complex the odd slots are exterior currents at positive multi-indices. Bracketing adds the indices. Each labeled even slot is an adjoint module at a nonnegative index. A current can act on it, and two module slots never merge. Taking symmetric tensors in the labels recovers one even species. Taking invariants and dualizing are exact here.

Keep the ordinary brackets along each primitive ray as the first boundary. Apply the finite transfer (Z2) of [Neighbors](NEIGHBORS.md) and the distinguished-slot argument in [Ten plus one](TEN-ONE.md) §1. This works for any number of labels. Each other merger strictly decreases the sum of the Euclidean norms of the ordinary indices, while the ray homotopy preserves each ordinary ray total and all labels. On a primitive ray $P$ the harmonic component with $p$ currents is color spin $p$ on indices $P,2P,\ldots,pP$. These indices over all rays are distinct. The minimum therefore forces exactly the filled lower layers and a set of $s$ top indices. Each labeled index is zero. Every such choice occurs on the harmonic page.

Work at one fixed total pair of derivative counts. To each configuration $C$ assign
$$
 f_C(L)=\sum_{A\in C}|\det(L,A)|,\quad L\in\mathbb R_{\ge0}^2 ,
$$
including the labels. Every term of the transferred boundary weakly decreases this function by the triangle inequality. At the minimum, distinct configurations give distinct functions. Restrict to $L=(u,1-u)$. The jumps in slope give all interior top indices after removing the common lower layers, and the endpoints give the two remaining multiplicities.

Take a maximal configuration of a transferred cycle in this pointwise order. Its coefficient satisfies the two projection conditions below. For a spin $p$ coupled to a spin one, the condition means **zero projection onto spin $p$**.

* Couple any occupied ray of spin $p$ to any one of the labels. Use the output with $p-1$ ordinary currents on that ray and the chosen label at $pP$. It has the same function $f$. Hence maximality leaves only the chosen configuration. The other labels cannot leave zero and return. A merger not collinear with the chosen ray strictly decreases some value of $f$. The distinguished row of Ten plus one and the local calculation of Neighbors §2 give the projection condition.
* Couple two consecutive occupied rays $P,Q$ with spins $p,1$ in either order. Use row (Z3), replacing $pP,Q$ by $pP+Q$. No label moves. We justify below why no other column in the support can reach that row. Neighbors §§1–2 then give the projection condition.

The occupied primitive rays are consecutive in a unimodular subdivision. Start with the axes. Between a unimodular pair the first interior lattice point in order of increasing degree is its sum, since interior points are strictly positive integer combinations. Inserting that sum preserves the determinant. Fill degrees below $d$ and insert just the chosen new primitive rays at $d$. Multiples do not change the subdivision. For $d=1$ an occupied pair is already the pair of axes.

Suppose $C'$ can contribute to the second row. Put $g=f_{C'}-f_C$. Outside the open cone between $P,Q$ we have $g\ge0$, since the row leaves the function unchanged there. On that cone $g$ is linear unless $C'$ adds the omitted point $T=P+Q$ of degree $d$. In the latter case
$$
                 g(T)=g(P)+g(Q)-2.
$$
The endpoint values are even integers, by equality of the total derivative pair. Negativity would force both values to be zero and $g(T)=-2$. On the sector from $P$ to $T$, this forces the linear function $g(L)$ to be $\pm2\det(P,L)$ by unimodularity. But on each sector $g$ is the determinant against twice an integral combination of degree-$d$ vectors. Indeed the signed sum differs from the unsigned sum by twice the negative part, and the unsigned sums agree. The coordinate sum of the resulting vector is divisible by $2d$. This contradicts $0<|P|<d$. Thus $C'$ dominates $C$, and maximality implies equality. The [integer enumeration](rows.py) checks this last implication for every top set through $d=10$ and every alternative column at the same pair, including omitted mediants. Its [counts](rows.txt) include 583,718 alternatives still allowed by the row inequalities. Ordering the columns matters.

## 2. What the color conditions imply

Use the harmonic polynomials $\mathcal H_p$ of degree $p$ on a three-vector $X$ for spin $p$. The unique projection of $\mathcal H_p\otimes\mathcal H_1$ to spin $p$ is, up to scalar, $\sum_a u_a\otimes e_a\mapsto\sum_a J_a u_a$ with $J_a$ infinitesimal rotations. For two spin-one factors the condition is symmetry.

For three factors of spins $1,p,1$ the two projection conditions force symmetry of the outer factors. Indeed write the tensor as $U_{ab}\in\mathcal H_p$, allowing arbitrary spectators. Then $\sum_a J_a(U_{ab}-U_{ba})=0$. Writing the difference as $\epsilon_{abc}v_c$ gives, up to convention, the operator $J_p\cdot J_1$ on $v$. By the diagonal Casimir its eigenvalues up to common scale are $p,-1,-p-1$, all nonzero. Thus the exchange holds.

Call ordinary factors of spin at least two high and all spin-one factors singletons. Two consecutive high rays would have primitive degrees at most $d/2$ each and sum at least $d$. Equality forces both degrees equal. They divide the determinant one, so $d=2$ and they are both axes. In this exceptional configuration there is no ordinary singleton. Otherwise the preceding exchanges make all ordinary singletons symmetric, and each high ray has a singleton neighbor if there is any ordinary singleton. Every label pairs with every ordinary ray. Two labels exchange across any one occupied ray by the same three-factor argument, using $r\ge1$. Hence all singletons, including the labels, are symmetric, and each high factor obeys the condition with every singleton.

Let the high spins be $p_1,\ldots,p_a$ and let $n=r+h-\sum_i p_i$. Write $A=\mathbb C[X_1,X_2,X_3]$. Dualizing the joint kernel with invariant inner products gives the scalar multiplicity in
$$
               \mathcal H_{p_1}\otimes\cdots\otimes\mathcal H_{p_a}
                    \otimes A_n                                      \tag{M2}
$$
modulo the linear relations $L_{p_i}=\sum_b X_b J_b$ on factor $i$ with coefficient degree $n-1$. This is an upper bound since only the indicated rows have been used. We show that multiplication to $A_{r+h}$ is injective on this quotient's scalar part.

## 3. Harmonic polynomial relations

Put $Q=X\cdot X$ and $I_p=\mathcal H_p A$. Harmonic decomposition gives
$$
 (I_p)_{p+n}=
 \bigoplus_{i=0}^{\min(n,\lfloor(p+n)/2\rfloor)}
                 Q^i\mathcal H_{p+n-2i}.                           \tag{M3}
$$
Indeed the Laplacian of $Q^i H_s$ for harmonic $H_s$ is $2i(2s+2i+1)Q^{i-1}H_s$. It follows by induction that $A_b$ has the analogous decomposition through $\lfloor b/2\rfloor$. Each $\mathcal H_s$ is irreducible by the highest null power and dimension $2s+1$. Multiplication by linear forms on $\mathcal H_s$ gives exactly $\mathcal H_{s+1}$ and $Q\mathcal H_{s-1}$, omitting the latter at zero. The second Laplacian vanishes. The first component contains a null power, and the other is detected by differentiating a nonconstant harmonic. Iteration gives (M3). Thus $(I_p)_b=A_b$ for $b\ge2p-1$, and every missing spin in any degree is below $p$.

All relations of $\mathcal H_p\otimes A_n\to A_{p+n}$ are generated by $L_p$. Multiplication kills its image because rotation around $X$ fixes the evaluation point $X$. Over the fraction field $L_p$ has one-dimensional kernel, by the weight-zero line at a generic nonisotropic axis. An explicit vector spanning that line is evaluation at $X$ in the dual harmonic basis, identified with the original representation by an invariant pairing. Its entries are polynomials of degree $p$ with no common factor, since their span contains powers of two independent null linear forms. Unique factorization then gives the entire polynomial kernel, with no denominators. The quotient by the linear relations at coefficient degree $n$ has dimension
$$
 (2p+1)(\dim A_n-\dim A_{n-1})+\dim A_{n-1-p}
   =(2p+1)(n+1)+\dim A_{n-1-p},
$$
where negative degrees are zero. This is the sum of the dimensions in (M3). This proves the one-factor assertion. The [Cartesian calculation](harmonics.py) checks the relation and multiplication matrices in 60 degrees and the exchange operator at spins one through eight. The compositions vanish over the integers. The two independent sets of modular lower ranks exhaust the middle dimensions in the [log](harmonics.txt).

For two high factors $p\ge q$, impose the relations on $q$ first. This gives $\mathcal H_p\otimes (I_q)_{q+n}$. A scalar in the kernel of multiplication from this space has the form $L_p y$ with invariant $y\in\mathcal H_p\otimes A_{q+n-1}$, by the preceding argument and compact averaging. Only spin $p$ in the coefficient space matters. It is contained in $(I_q)_{q+n-1}$ since every missing spin is below $q$. Thus the relations on $p$ already kill this kernel. When $n=0$ the required spin cannot occur in $A_{q-1}$. When $n\ge q$ the coefficient space is full and this reasoning proves injectivity in every spin.

Suppose there are at least three high factors. Then $d\ge4$. The axes have spins $d-1$ or $d$. Use the larger axis spin $p$ and one interior high spin $q$ first. We have
$$
       2\le q\le\lfloor d/2\rfloor,\quad n\ge d-2,\quad
       n\ge q,\quad q+n\ge p .
$$
Indeed, for each $\lfloor d/2\rfloor<i<d$ the two rays $(1,i-1),(i-1,1)$ are distinct occupied singletons. The first two factors thus give injectivity in all spins. Their product fills $A_{p+q+n}$ and is still surjective with one less singleton. For the latter use $q+n-1\ge2q-1$ first, then $q+n-1\ge p-1$ in (M3).

Add any remaining high factor of spin $a\le p$. After quotienting the previous factors, a relation in the product with $\mathcal H_a$ is generated by $L_a$ with one lower coefficient degree. Every such coefficient lifts using the preceding product with one less singleton. The quotient therefore remains injective. Both surjections persist by (M3), since the available coefficient degrees only increase. This proves the assertion for all numbers of high factors, including zero where multiplication is the identity.

## 4. Counting

The only color scalars in $A_{r+h}$ are the powers of $Q$, one line for even $r+h$ and zero for odd $r+h$. Order the configurations by a linear extension with larger functions first. Among cycles whose earlier coefficients vanish, the next coefficient is subject to §§1–3. It contributes at most one scalar in even total parity and none in odd parity. This filtration argument requires no linear independence between the chosen rows of different configurations.

There are exactly $\binom{d+1}{s}$ configurations, one for each choice of the top indices. The explicit independent restrictions in [Pencil](Pencil.md) attain the upper bound, proving (M1). In particular at $(r,j)=(10,24)$ only $W_4$ can occur, and at $(11,28)$ only $\Lambda^2 W_4=W_6\oplus W_2$ can occur. Neither contains a derivative scalar. At $(9,20)$ the result is a line for every odd $h$. All three statements concern the polynomial group before any further rank comparison.
