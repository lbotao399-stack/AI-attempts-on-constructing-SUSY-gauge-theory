# A chiral-square homotopy on arbitrary jets by two-chart descent

This note addresses the all-jet extension question of [Quantum-BPS-Ring §9](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/09-secondary-pairing.md) in the formal SU(2) fan model. We give an existence proof, with a recursion by cochain primitives. The reason the square can be treated is that the negative Laurent coefficients of a closed insertion in one chart become boundaries on comparing with the other chart. They control the difference between squaring and taking a constant term. The argument uses the ordinary current cohomology bound proved in [the extension note](pure-extensions.md). Both arguments await independent review.

## 1. Statement

Use the absolute square-zero fan differential $d=\sum h^j q_j$, with $q_0 c=[c,c]/2$, as in [rigidity.md §1](../overlap_quantum_supercharge_rigidity_20261229/rigidity.md) in the normalization of [our charge](quantum-q.md). Its extension to the undifferentiated ghost is used in the **formal construction**. We do not assume that a physical charge on gauge-invariant operators has such an extension. Restrict the answer to the invariant relative algebra. Write $D=[d,-]$. Let $S=2\operatorname{tr}(c_{10}c_{01})$ and let $a$ be the pure-ghost primitive $q_0 a=S^2$ of [the secondary note](secondary.md).

**Theorem.** In the pure coefficient class of the extension note there are scalar operators $L=M_S+O(h)$ and $H=M_a+O(h)$ on arbitrary jets, with the bidegrees and ghost numbers of the secondary note, such that
\[
                         DL=0,\qquad DH=L^2 .                         \tag{1}
\]
Moreover **every** scalar $L$ in this class with the indicated tree term and $DL=0$ admits such an $H$. At order $j$ the two operators replace precisely $j$ even letters by two and three ghosts respectively. All higher operations are locally finite on polynomials. In particular these identities imply
\[
                 [L,H]=0,\qquad H^2=0
\]
strictly, since the operators supercommute in this class. This does not identify the resulting $H$ with an independently chosen marked associator on chains.

By [the normalization calculation](secondary.md), this gives $dw=LX$ and $\lambda(HX-Lw)=h$ in this formal model. For the application to a marked product use the pure-left graph argument and its chain hypothesis in [the extension note §1](pure-extensions.md). An application to the physical lowering coefficient still requires a comparison of the **transferred physical** data. The equations of the present note are diagonal in the physical filtration.

## 2. A displaced ghost solving the full equation

Let $\zeta$ be the displacement of the pure-ghost input, the right argument being rooted at zero. Let $u$ record Taylor shifts of one left ghost, and $v_i$ the shifts for testing $j$ even derivatives on the right. Put $K_a=\mathbb C[\zeta_1,\zeta_2,\zeta_a^{-1}]$ for $a=1,2$ in chart subscripts. Use the product algebra of pure coefficients, allowing $c(0)$ temporarily. We construct a colour adjoint odd series
\[
 U(\zeta,u)=U_0+\sum_{j\ge1} h^j U_j,\qquad
 U_0=c(\zeta+u),\qquad
                D U=\tfrac12[U,U].                                  \tag{2}
\]
The bracket on the right is the colour Lie bracket extended over the supercommutative coefficient algebra. Each $U_j$ is linear in ghost jets, has exactly $j$ derivatives on even letters, and for $j>0$ has no zero ghost. To test its coefficients, feed the derivative slots the letters $b(v_i)$ with all colour choices. Ordinary jets use Taylor factorials. At fixed $u,v_i$ indices and fixed output ghost index the coefficient is in $K_a$. At fixed $h$ order and a particular monomial in $\zeta$ the output jet order is fixed by homogeneity. More explicitly a term with total output jet order $J$ and total $u,v$ order $I$ has displacement degree $J-I-2j$.

All operations here are defined coefficientwise. Multiplying pure operators only partitions the derivative slots. Acting by $D_i$ differentiates an even output of the fan or applies a ghost derivative to the coefficient. At fixed output jet orders and input derivative slots the intervening orders are bounded, since a fan adds $2i$ derivative indices. For example in a contraction on a ghost of the coefficient its index is bounded by the sum of the output jet orders. For a derivative on the fan's even output the consumed index is bounded by the fan inputs plus $2i$. Thus no infinite Laurent sum at a fixed tuple of indices enters. One should not invert a series in the ghost jet completion without a separate argument.

### First correction

Use the one-loop chart join of [descent.md §1](../overlap_quantum_supercharge_rigidity_20261229/descent.md) on a **single** left ghost and one right even letter. In the stored units $U_1$ is twice $Y_a$, in the notation of descent (2)–(3). For instance in the first chart the kernel on those letters is the bracket contraction with
\[
         -\frac{2}{(\zeta+u-v)_1}
           \int_0^1 \partial_2 c(v+t(\zeta+u-v))\,dt .
\]
For the other chart exchange the axes and change the sign. Taylor-expand the denominator in $u,v$ at zero. This is a derivation from the algebra of left ghost polynomials to the pure operator algebra along $c(u)\mapsto c(\zeta+u)$. The order-one equation reads
\[
          (D_0-\operatorname{ad}_{U_0})U_1=-D_1 U_0 .
\]
Indeed $D_1$ on ghost multiplication is the cross triangle with the right word. The input tree variation of the left ghost is the bracket of $U_0$ with the join, and the output and right-input terms give $D_0$ on the join. This is exactly the two-letter identity of descent (3), with $q_1=-2\operatorname{fan}_1$. The formulas retain all Taylor derivatives. The join has a differentiated output ghost.

### All remaining corrections

Put $\nabla=D_0-\operatorname{ad}_{U_0}$. At fixed order $j$ its complex on colour-equivariant coefficients without zero ghosts is the relative cochain complex of $\mathfrak l=\mathfrak{sl}_2\otimes\mathbb C[x,y]$ with **$j+1$** adjoint evaluation slots, at
\[
                         \zeta+u,\quad v_1,\ldots,v_j,
\]
over $K_a[[u,v_1,\ldots,v_j]]$, symmetrized in the last $j$ slots. The left slot here is a value in the adjoint, not a derivative of a ghost. To see the differential, pairing a ghost coefficient with a polynomial current gives its cochain argument. The tree commutator on derivatives of even jets gives the adjoint action at each $v_i$. The extra bracket acts at $\zeta+u$. Both actions have the same sign, opposite the usual Chevalley–Eilenberg convention if $q_0 c$ has the positive bracket. The tree variation of the ghosts gives the argument-bracket terms. The constant-current part cancels by equivariance. This is the computation of (1) in the extension note with one extra adjoint slot.

The coefficient ring is flat over the polynomial ring of the $j+1$ positions. Indeed first adjoin $\zeta$, localize, translate the first position by $\zeta$, then complete in $u,v_i$ over a Noetherian ring. Apply the collision filtration as in [separated.md §2.3](separated.md) with this flat base change **before** taking algebraic cochains. The lower bound on relative degree is $j+1$, also on the intersection of the two charts. Only this strict lower bound, not the assertion about the degree of the lowest group, is needed in (2).

If the previous orders have been solved, the first defect in $DU-[U,U]/2$ is a $\nabla$-closed two-cochain by $D^2=0$ and Jacobi. It is relative. Indeed the $D_i$ for $i>0$ produce only positive output ghosts when acting on a positive coefficient, and on $U_0$ the contraction consumes its one ghost. The other terms in the defect involve positive corrections or the relative differential. For $j\ge2$, $2<j+1$, so there is a relative primitive with the required sign. Project to the indicated total homogeneity and the slot symmetries. This proves (2) on both charts.

## 3. Comparison on the overlap

Extend both solutions to $K_{12}=\mathbb C[\zeta_1^{\pm1},\zeta_2^{\pm1}]$ with the same completions. They are related by successive changes starting in positive $h$ order, each obtained by integrating
\[
                        \dot U = D Z-[U,Z]                            \tag{3}
\]
with $Z$ a colour-equivariant even zero-cochain of positive order. The flow preserves (2) by Jacobi. At the first order $j$ of disagreement the difference is a relative one-cocycle. Since $1<j+1$ it is $\nabla Z_j$. The time-one flow with $Z=h^j Z_j$ removes the discrepancy at that order. The derivative slots, scaling and absence of constant ghosts are preserved. Each integration is polynomial in time to any prescribed finite order.

Substitution of $U$ for the ghost series gives an algebra map $\Phi_U$ from ghost polynomials including the zero ghost to pure operators. Equation (2) makes this a chain map from $q_0$ to $D$. On relative polynomials take only positive Taylor derivatives in $u$, so neither $\Phi_U$ nor its variation requires a zero ghost on these inputs. Along (3), let $I_Z$ be the odd derivation along $\Phi_U$ taking the ghost generator and its jets to $Z$ and the corresponding jets. Then
\[
                   \dot\Phi_U=D I_Z+ I_Z q_0 .
\]
On the generator this is $DZ+[Z,U]$, and both sides are derivations along $\Phi_U$. Invariant relative polynomials give invariant relative operators including in this homotopy. In particular for $P_a=\Phi_{U^{(a)}}(S)$ the flows give
\[
                         P_1-P_2=D R,\qquad R=O(h)                   \tag{4}
\]
on the intersection, choosing the direction of comparison accordingly. The powers of $\zeta$ are Laurent polynomial coefficientwise, also in $R$.

## 4. Taking a constant term without losing the square

Set $P=P_1$ and $A=\Phi_{U^{(1)}}(a)$, where $a$ is the three-ghost primitive. Thus $DP=0$ and $DA=P^2$. Use a subscript $[r,s]$ for a displacement coefficient. Put $L'=P_{[0,0]}$. In chart one all powers of $\zeta_2$ are nonnegative, so only $\zeta_2$ power zero can enter the constant term of the square. Moreover for $r>0$,
\[
                          P_{[-r,0]}=D R_{[-r,0]},
\]
since chart two has no negative powers of $\zeta_1$. Define
\[
           H'=A_{[0,0]}-2\sum_{r>0} R_{[-r,0]} P_{[r,0]} .            \tag{5}
\]
At fixed perturbative order, output word and tested even slots, the possible partitions are finite and each coefficient is a Laurent polynomial. Hence this sum is locally finite. The two terms in the square with a given pair of opposite nonzero exponents are equal since $P$ is even. Taking $D$ of (5) gives $DH'=(L')^2$, including the sign of the subtraction. The tree terms are $M_S,M_a$. The constant term fixes the required total derivative shifts. The maps are colour invariant, but this choice of chart need not respect the dotted rotation group.

## 5. Rotation and the choice of chiral multiplication

We need a comparison stronger than uniqueness with a prescribed first correction. For the ordinary currents of SU(2) one has
\[
                        H^2(\mathfrak l,\mathfrak g;\mathfrak l)=0 .
\]
Indeed a relative two-cochain has the form $[a,b]\phi(f,g)$ on $af,bg$ with $\phi$ symmetric, bilinear and zero on a constant argument. This is the multiplicity-one bracket in the tensor square of the triplet. The cocycle equation is associativity to first order for $fg+\epsilon\phi(f,g)$, with $\epsilon^2=0$. To check necessity, the three nested colour brackets in Jacobi have just the common linear relation. Taking the first and third colours equal and the second noncommuting with nonzero double bracket equates the corresponding two coefficients, and permuting does the rest. The deformed commutative algebra is unital. Substitution of the two coordinate generators in its deformed multiplication gives a homomorphism from the ordinary polynomial algebra over the dual numbers reducing to the identity. It is an isomorphism since its difference from the identity is divisible by $\epsilon$. Its linear correction gives the relative primitive. This proof works for all algebraic homogeneous cochains.

It follows that any two closed pure $L$'s with the same tree term differ by $D Z'$ in positive orders. At order one use the preceding vanishing, at order two use the lowest-degree estimate of [the extension theorem](pure-extensions.md) for derivative shift six, and at higher orders use strict vanishing. This works also without rotation equivariance, retaining the total derivative shift. If $L=L'+D Z'$ with $Z'$ odd, set
\[
                   H=H'+2Z'L'+Z'D Z'.                               \tag{6}
\]
Then $DH=L^2$ by direct multiplication. To obtain scalar solutions, first take $L$ to be the rotation projection of $L'$, which is closed since $d$ is equivariant. Use (6), **then** project the resulting $H$ to scalars. The target $L^2$ is already scalar. For a prescribed scalar closed $L$ simply use (6) with that $L$ before projecting $H$. These projections are finite at each fixed total jet degree. Scalar rotation weight and total derivative shift give the bidegrees in the statement. This completes the proof.

## 6. Limits of the construction

The primitive in (5) is constructed in the algebra of pure differential operators. Conjugation by an unrestricted map of the full physical complex may change this subalgebra. In particular one cannot replace the physical square homotopy by (5) while keeping fixed the physical secondary operation without checking its class. The calculation fixes that class **within** the specified operator model. Establishing an appropriate microscopic comparison and the value of the separated condensate are separate problems.

## 7. First-order check and a general consequence

Write $Y_1$ for the first-chart join before the coefficient two, and $y$ for the cross contraction with kernel $1/(\zeta_1\zeta_2)$ in descent (1). Its sign when removing a left ghost is the exterior sign of moving that ghost to the front. From $Y_2-Y_1=[\delta,y]$ one may take the first comparison on $S$ to be $-2y(S,-)$. At first order (5) reads
\[
 H'_1=2\operatorname{CT}Y_1(a,-)
     +4\sum_{r>0} y(S,-)_{[-r,0]} M_{S_{[r,0]}} .
\]
Here the left spectators in both kernels and the last $S$ are translated, and the right spectators are fixed. This expression tests the sign and the two different factors of two. For a contracted ghost of index $(p,q)$ against an even jet of index $(i,j)$ the differentiated pole coefficient is $(-1)^{p+q}(i+p)!(j+q)!$. The other ghost of $S$ must supply $j+q+1$ powers of the second variable and fewer than $i+p+1$ powers of the first to leave a negative first power. [The test](test_charts.py) checks the two first-order equations on all 45 single even jets of total degree through four, retaining the absolute zero ghost. At first order one may project both equations directly to scalars because they are linear in the corrections. On $B$ this gives the 9-term and 133-term images of the secondary calculation.

There is also a ring map before choosing scalar representatives. For any two invariant relative $q_0$-closed pure-ghost polynomials $p,q$, let $L_p$ be the constant term of $\Phi_{U^{(1)}}(p)$. Their product in $D$-cohomology satisfies $[L_{pq}]=[L_p][L_q]$. Indeed the proof of (4) works on each closed input, and in the constant term of the product every pair of opposite nonzero exponents has a boundary factor and a closed factor. Exact inputs give boundaries by the chain identity. This gives a unital map from the pure-ghost cohomology, with its usual product, to the cohomology of the pure operators. It claims neither injectivity nor identification of the entire mixed-jet algebra.
