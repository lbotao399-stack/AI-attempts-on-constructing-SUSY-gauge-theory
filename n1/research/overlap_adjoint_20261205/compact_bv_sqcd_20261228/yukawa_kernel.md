# Yukawa couplings between chiral zero spaces

In the [two-color formula](sqcd_two.md) the residual sector has zero modes for **both** kinds of spinor. Separate minimality of their kernels is insufficient. One needs the scalar multiplication between the kernels to have large rank. We give a local connection variation argument and pass it to the actual lattice. Its smooth part works for a larger class of pairs of colors.

## 1. Pairing theorem

Take the smooth setting of [Minimal kernel sections 1–2](minimal_kernel.md). Let $R_1,R_2$ be nontrivial irreducible unitary representations of a compact connected Lie group. Suppose their positive quadratic Casimirs for some common invariant metric are **different**. Fix a chirality $\sigma$ and an equivariant, nonzero complex bilinear pairing of the fibers
$$
     Y:(S_\sigma\otimes R_1)\otimes(S_\sigma\otimes R_2)\longrightarrow E .
$$
The coefficient in local orthonormal and spin frames is fixed, for instance spin contraction by the alternating two-spinor form and a fixed color intertwiner. Fix any nonempty open coordinate ball $B$ and allow connection changes supported inside it. At a dense open set of smooth connections in these perturbations, the two kernels are minimal and the following holds. For **every** nonzero $u\in K_1$, $v\in K_2$ in the chosen chiral kernels,
$$
                          Y(u,v)|_B\not\equiv0.                    \tag{1}
$$
In this statement one can fix a closed perturbation ball strictly inside $B$ with nonempty interior and prove the result using just its interior. If either kernel is zero the pairing part is vacuous.

Equivalently, take the subspace of complex bilinear forms on $K_1\times K_2$ obtained by integrating against smooth dual tests in $B$. At any nonzero vector of one space the induced functionals exhaust the full dual of the other. This property will be called transitivity here. There is no claim that all matrices are obtained simultaneously by a linear test.

The stronger [kernel product theorem](kernel_products.md) below this argument in the reading order proves full interpolation and also handles equal Casimirs. The proof here suffices for the defining-color application.

## 2. Control of moving linear relations

Within any given open set of connections take a smaller open set where both kernels are minimal and of constant dimensions, using Minimal kernel. Put $S_i=S_\sigma\otimes R_i$ in the local frames. Choose a smaller ball of allowed variations inside $B$ and use that ball for both tests and variations below. For the linear map
$$
           K_1\otimes K_2\ \longrightarrow\ C^\infty(B,E),\qquad
              u\otimes v\longmapsto Y(u,v)|_B
$$
take a point of maximal rank within this open set. A finite number of smooth compactly supported dual tests witness that rank by integration, since they separate the image. Shrink the neighborhood so the same minor stays nonzero. Choose smooth kernel frames $u_i,v_j$ by spectral projections from fixed smooth vectors. The tests now describe **all** linear relations, and Gaussian elimination with free coefficients fixed extends any given relation $M=(M_{ij})$ smoothly along local smooth variations. The zero-rank case needs no tests. We use the same notation $B$ for the smaller ball.

There is a useful regularity detail. In a variation $i\gamma_\mu T\,\phi$ of the Dirac operator, each entry of $\dot M$ can be expressed by integration against $\phi$ with a smooth density on the ball. Indeed in the derivative of each fixed test integral the term $-G i\gamma_\mu T\,\phi u_i$ of [Minimal kernel (1)](minimal_kernel.md) is paired with a smooth section. Passing the reduced inverse $G$ to that section gives a smooth section by elliptic regularity. The kernel components for the projected frames have the same property. Explicitly $\dot P=-G\dot D P-P\dot D G$ for the zero projection $P$, by differentiating $DP=PD=0$ and $P^2=P$. Apply this identity to the fixed smooth defining vectors. The differentiated finite elimination therefore has the asserted regularity. There is no point evaluation of the variation hidden in $\dot M$.

Consider the linear space of constant complex rows $L$ on $S_1\otimes S_2$ for which
$$
     L\!\left(\sum_{ij}M_{ij}u_i(x)\otimes v_j(x)\right)=0          \tag{2}
$$
on the ball, for all these nearby connections and **every** relation at that connection. It contains every component of $Y$. Differentiate (2) at a fixed $x$ with respect to arbitrary real $\phi$ supported away from it. The coefficient of $\phi(y)$ is zero for $y\ne x$. The relation and frame terms just discussed are smooth in $y$. The singular terms from the two reduced inverses both have the argument order $(x,y)$, since the pairing is bilinear. By [Minimal kernel (3)](minimal_kernel.md) take $x-y$ along direction $\rho$, multiply by $|x-y|^3$ and take the limit. Up to a common nonzero constant we obtain (2) for the row
$$
     L\,\big[(A\otimes T_1)\otimes 1 + 1\otimes(A\otimes T_2)\big],
       \qquad A=(\gamma_\rho\gamma_\mu)|_{S_\sigma},\qquad
                        T_i=dR_i(T).                               \tag{3}
$$
The $A$ span the full complex two by two matrices by the Clifford relations. The original variations are real, and the resulting row identities may be combined complex linearly.

## 3. Separating two Casimirs

The rows are closed under right action by (3), hence also under Lie brackets, products and linear combinations of those actions. Write a pair $(P_1,P_2)$ for the Lie action $P_1\otimes1+1\otimes P_2$. Take brackets in (3) for two spin matrices $A,B$ and the **same** color direction, and sum over an orthonormal color basis. Removing a minus sign gives
$$
                   (c_1[A,B]\otimes1,c_2[A,B]\otimes1)
$$
with the positive Casimirs $c_i$. Commuting these actions again gives the same family with $c_i^2$ in place of $c_i$, since the traceless spin algebra is perfect. The matrix with rows $(c_1,c_2)$ and $(c_1^2,c_2^2)$ is invertible. Thus all traceless spin actions are available separately on the two factors. Bracketing these with (3) produces every traceless spin matrix tensored with any color generator on just the selected factor. In the associative algebra of actions on that factor, multiplying twice with the same traceless spin involution also gives identity spin tensored with any generator. Irreducibility and connectedness then give the full endomorphism algebra on that factor, as in [Minimal kernel section 3](minimal_kernel.md#3-closure-under-color-multiplication). Products give the entire endomorphism algebra on the tensor product.

It follows from a single nonzero component row of $Y$ that **every row** satisfies (2). Therefore at every connection of the constant-rank neighborhood, a relation implies that the whole pointwise tensor in (2) vanishes. If the relation were decomposable with both kernel vectors nonzero, this would give $u(x)\otimes v(x)=0$ on the ball. Unique continuation excludes this by first taking an open set where $u$ is nonzero. This proves (1) on an open subset of each original neighborhood. The property itself is open at minimal kernels by compactness of the two unit spheres, or the finite test criterion below. This proves the density and openness assertions.

## 4. Repeated columns and the lattice

Let $\mathcal Y$ be the linear space of matrices $K_2\to K_1^*$ furnished by the tests. For any fixed $a\ge1$ put $a$ independent matrices side by side. The resulting linear space is still transitive on the domain $K_2^{\oplus a}$, by varying one column block at which the input is nonzero. In particular some such matrix has rank
$$
                   \min(\dim K_1,\ a\dim K_2).
$$
Indeed at a maximum-rank matrix of smaller rank one could pair a nonzero right and left null vector by another member of the space. In bases adapted to the first matrix this gives a nonzero linear term of a minor one size larger along the line to the second. Transitivity also survives projection of the range onto any quotient. The existence of a nonzero maximal minor is a polynomial condition in the tests. Any real form of their finite-dimensional complex parameter space is Zariski dense, so the existence conclusion applies also when the independent complex parameters are the complexification of real scalar coordinates.

Choose finitely many tests spanning $\mathcal Y$ at the smooth connection. The sum of the squared moduli of their pairings has a strictly positive minimum on unit vectors in both kernel spaces by (1). At the sampled links the kernel frames can be chosen converging in discrete $L^2$ to the samples of the smooth frames, by the order-$a_{\rm lat}$ gap above the minimal kernels and the order-$a_{\rm lat}^2$ consistency of [Minimal kernel section 4](minimal_kernel.md), where $a_{\rm lat}$ is the spacing. Smooth bounded test multiplication, Cauchy–Schwarz and Riemann sums give convergence of the finite matrices in these frames. The positive minimum therefore persists at all sufficiently fine cutoffs. It persists also under any link displacement $o(a_{\rm lat})$ preserving the index, by the gapped sign estimate and separation above the forced zero spaces. This includes the modulation in [Complement](complement_kernel.md). At each such cutoff all asserted conditions hold on a nonempty open set of supported links.

## 5. SQCD application

For $SU(2)$ take $R_1=\mathrm{ad}_{\mathbb C}$ and $R_2=F$ or $\bar F$ defining, with $c_1=2,\ c_2=3/4$ for the stated color normalization. The tensors in the positive Yukawa vertex of [Regulator (8)](regulator.md) are nonzero on each defining and dual pair. Use the common open condition for both, which also follows by the equivalence of $F$ and $\bar F$. At positive index $j$ there are $4j$ adjoint and $j$ defining positive modes. For $b=1,2$ defining pairs, the complexification of the real scalar test space permits $2b$ independent tests of the respective defining or dual tensors. This follows directly by splitting $W_{\mathbb C}$ into the two color copies per pair, interchanged by its bilinear metric. The projection of the Yukawa coupling between the two positive zero spaces therefore has full column rank $2bj$ for some **real** scalar array. One may confine it to samples of the chosen ball. The assertion retains $\dim\ker(1-D_F)=j$ by section 4. The same reasoning works in $SU(d)$ with $2dj$ adjoint zero modes and $b\le d$, since $d$ and $(d^2-1)/(2d)$ are different. This is a statement about the chiral zero-space matrix. Its use in a positive coefficient is given in [Positive scalar response](sqcd_response.md).

[Finite checks](check_yukawa_kernel.py) exercise the two-Casimir separation and compact spin conventions. The local variation and unique continuation arguments are analytic.
