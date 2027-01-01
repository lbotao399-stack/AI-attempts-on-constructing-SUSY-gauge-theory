# An all-orders extension theorem for chiral multiplication and its square homotopy

This is a formal result about the perturbative BV complex. Its application is to [the small normalization test](secondary.md) and the arbitrary-jet problem in [Quantum-BPS-Ring §9](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/09-secondary-pairing.md). We use the ordinary polynomial current algebra in the proof, with no odd variable in that Lie algebra. In this case the lowest possible cohomology with tensor coefficients has a useful degree bound.

[Two-chart descent](all-jets.md) gives a separate construction of the low orders and of the full homotopy in the absolute formal fan model. The extension criterion below only needs the pure operator complex and its cohomology bound.

**Extension theorem.** Use $d=\sum h^i q_i$ of [the charge note](quantum-q.md). Work in the class of operators with pure positive-ghost coefficients and only derivatives with respect to even jets, with $j$ such derivatives at order $h^j$. Allow all jet indices. Work on invariants and with the gradings of [the secondary note](secondary.md).

1. A solution of $[d,L]=0$ through order two on all jets extends to all orders in this class. With fixed terms through order one any two full extensions differ by a $[d,-]$ boundary in this class.
2. Fix such a full $L$. A solution of $\{d,H\}=L^2$ through order **three** on all jets extends to all orders in this class. With fixed terms through order two any two full extensions differ by a $[d,-]$ boundary in this class.

In particular there is no new obstruction at order four for the square homotopy. The finite checks with bounded derivative inputs in the cited work do not supply the all-jet premise through order three. The theorem gives extension and comparison, not an explicit choice of every higher coefficient.

## 1. Why the operator class occurs

In the formal pure BF product, a chiral insertion $S$ on the left has only ghost letters. Put the other input at the root. Use the marked graph prescription and chain identity of the [pinned all-loop source](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/sources/all-loop/main.tex), in particular its product forest proposition with label b-00355, and the convention of eq-D-lambda. Here is the specialization needed.

A component of $t$ cubic interactions uses $t-1$ physical edges internally and $t+1$ spokes to the two insertions. Each physical edge pairs one $b$ and one ghost. There is one unused $b$ in the component after its internal edges. Reaching the left insertion uses that $b$. Therefore exactly one spoke ends on the left and the other $t$ all consume $b$'s on the right. The single surviving interaction letter is a ghost. Root spectators are untouched because the eliminated root momentum does not differentiate them. This proves the form of $L_j$ for every $j$. The same reasoning works for a general pure-ghost insertion on the left. In passing to relative outputs one discards undifferentiated ghosts after the invariant cancellations or takes the component independent of the constant ghost in a relative product. The argument about symbols presupposes a chain identity on relative inputs.

This gives the one-letter replacement property for $\theta$ and the pure coefficient property for $L_2$ used in the secondary note, for that graph model. It is insufficient to produce the required square homotopy. In particular a common-root identity comparing $A\star(D\star F)$ with $D\star(A\star F)$ reduces to a tautological commutator for $A=D=S$. A homotopy between $(S\star S)\star F$ and $S\star(S\star F)$ is different. No marked product comparison for the selected microscopic measure is assumed in the algebraic theorem.

## 2. The coefficient complex

Let $\mathcal P^r_m$ denote invariant operators of the indicated form with $r$ ghosts and $m$ even derivatives. Write $D_i=[q_i,-]$ with the graded commutator. Then
\[
         \mathcal P^r_m\mathcal P^s_n\subset\mathcal P^{r+s}_{m+n},
       \qquad D_i\mathcal P^r_m\subset\mathcal P^{r+1}_{m+i}.
\]
Indeed a fan acting on even letters alone has one even output and one ghost, and a fan acting on one ghost has two ghost outputs. In a commutator only a derivative on the unique even output or the unique ghost derivative on a coefficient can contribute. Terms without a cross action cancel. These operators supercommute among themselves. The operator $D=\sum h^iD_i$ is a derivation and squares to zero on invariants. The action of the pure coefficient operators there is faithful. By [relative.md Lemmas 3–4](../overlap_quantum_supercharge_rigidity_20261229/relative.md), a vanishing operator has symbol in the rotation ideal. Evaluating the symbol at zero even fields and zero ghost momenta kills that ideal and leaves the whole pure symbol. Thus the symbol vanishes, and there are no lower terms at fixed $m$.

Put $\mathfrak l=\mathfrak g\otimes\mathbb C[x,y]$ with $\mathfrak g=\mathfrak{sl}_2$. For homogeneous derivative shift $a$ the complex with differential $D_0$ is the degree $-a$ part of
\[
              C^r(\mathfrak l,\mathfrak g; S^m\mathfrak l).            \tag{1}
\]
A derivative on an even jet corresponds to a monomial in a copy of $\mathfrak l$ using the trace duality and Taylor factorials. A ghost coefficient is an alternating form on positive currents. The tree variation of a ghost gives the argument brackets, and commutation with the tree action on even letters gives the adjoint action on the $m$ slots. This proves (1) up to a common differential sign. The degree of a cochain is polynomial degree in its value minus total polynomial degree of its arguments. At fixed homogeneous shift the algebraic and operator descriptions agree. Projections to a prescribed degree and then to a rotation scalar are available on cochains, coefficient by coefficient.

## 3. Lowest-degree current cohomology

**Lemma.** With algebraic cochains, for $m\ge1$,
\[
 \begin{split}
 H^r(\mathfrak l,\mathfrak g;\mathfrak l^{\otimes m})&=0\qquad(r<m),\\
 H^m(\mathfrak l,\mathfrak g;\mathfrak l^{\otimes m})_d&=0\qquad(d<-m).
 \end{split}                                                        \tag{2}
\]
The same holds with symmetric coefficients. We include details of the second bound since the first alone would leave the fourth obstruction.

Use the polynomial ring $O$ on $m$ labelled positions $z_i\in\mathbb C^2$. The tensor module is $O\otimes\mathfrak g^{\otimes m}$ with the current acting by evaluation at the positions. First take absolute cohomology. Use [rigidity.md §§3–4](../overlap_quantum_supercharge_rigidity_20261229/rigidity.md) with the odd variable omitted. The isolated-point lower bound there uses only a zero centre of each site algebra and interpolation at the isolated sites, and therefore applies to $\mathfrak g$. The filtration by collision strata gives the lower bound $2(m-|\pi|)+s$ for a partition $\pi$ with $s$ singleton blocks. This is at least $m$ and equality requires every other block to be a pair.

Fix such a partition with $p$ pairs, $2p+s=m$. On the open chart separating different blocks by one linear form $\ell$, let $R$ be $O$ with all those differences inverted, and let $E$ be the localized top local cohomology along the pair diagonals. Its degree in the support filtration is $2p$. It suffices to bound degree-$s$ Lie cohomology on this chart and then impose compatibility on overlaps. Regard the chart cochains as $R$-linear cochains of $\mathfrak l_R=R\otimes\mathfrak l$, by scalar extension of the arguments. This is a reformulation of the cochains with values in the localized module, with no localization of an infinite cochain product.

### 3.1. Separating all singleton slots on cochains

Write the coefficient as $M'\otimes M$, where $M'$ carries $E$ and the pair colours and $M$ the $s$ single adjoints, with tensor products over $R$. Evaluation on the singletons has kernel $J=\mathfrak g\otimes I$, with $I$ the ideal in $R[x,y]$ vanishing at all singleton sites. The quotient is the sum of $s$ copies of $\mathfrak g_R$. The extension is split as modules by polynomial interpolation. In the Hochschild–Serre sequence the degree-$s$ cohomology injects by restriction into
\[
             (H^s(J;M')\otimes M)^{\mathfrak g_R^s}.                  \tag{3}
\]
Indeed at row $b<s$ the product of any $b+1$ distinct site augmentation ideals acts as zero on $H^b(J;M')$, by the interpolation argument in rigidity.md Proposition 1. In its resulting finite filtration some site acts trivially on each quotient. Tensor with $M$ and take that site's cohomology first. The adjoint of the ordinary simple site has zero cohomology in **every** degree, by the quadratic Casimir homotopy, also after tensoring with a trivial $R$-module. Thus these rows vanish in all columns. This argument uses the ordinary algebra here.

We detail why a class in (3) is detected by one first derivative at each singleton. This avoids splitting boundary modules over $R$. If $s=0$ go straight to §3.2. Choose interpolation polynomials $e_i$ equal to one at singleton $i$ and zero at every other position, including both members of every pair. For example take the product of the normalized linear differences with all other positions. On $C^\bullet(J;M')$ consider compositions of two current Lie derivatives for each $i$, summing their colours against dual bases normalized to give the identity Casimir on the adjoint. They act trivially on the extra factor $M$. Use the following polynomial in the $2s$ current arguments $x_{ia}$, with $a=1,2$:
\[
    \prod_{i,a} e_i(x_{ia})\
    \prod_{i<j}\prod_{a,b=1}^2
       \frac{\ell(x_{ia}-x_{jb})}{\ell(z_i-z_j)}.                     \tag{4}
\]
An arbitrary extra polynomial in $x_{11},x_{21},\ldots,x_{s1}$ can be included. Expand into products of single-variable polynomials and use each as the polynomial part of its Lie derivative. Denote the resulting cochain operator by $P_Q$ for extra polynomial $Q$ and write $P=P_1$. The order of the site pairs is fixed. These are cochain maps since the currents normalize $J$. On classes in (3) they act as multiplication by $Q(z_1,\ldots,z_s)$ with singleton labels understood. In fact the currents act on the first cohomology factor via their singleton values and invariance moves their action to the dual of $M$. The two derivatives at each site give its Casimir. The interpolation factors ensure there are no other evaluations.

On cochains none of the derivatives can hit $M'$ because of the $e_i$. If two sites hit the same argument the corresponding linear difference in (4) kills the term. Thus $P_Q$ vanishes on degrees below $s$, and annihilates degree-$s$ boundaries. At degree $s$ the two derivatives of each site must hit one common argument, with distinct arguments for distinct sites. The two colour actions give the identity on that argument. The resulting operation is precomposition with multiplication by a symmetric polynomial in the $s$ argument positions, summed over assignments of sites to arguments. In particular $P$ in that degree commutes with all current actions. For a symmetric $Q$ one has $P_Q=Q P$ in this description, where $Q$ now multiplies the arguments.

Let $\omega$ represent a class in (3). Then $\omega'=P\omega$ is cohomologous to it and invariant under the combined current action already on cochains. Indeed a combined Lie derivative of $\omega$ is exact, and $P$ kills it. Also $P^2\omega=P\omega$ and $P P_Q\omega=Q(z_1,\ldots,z_s)P\omega$ since the corresponding differences before applying the outer $P$ are exact. By symmetry of the polynomial multipliers, for every symmetric $Q$ this gives
\[
                \omega'(Q F)=Q(z_1,\ldots,z_s)\,\omega'(F).
\]
Consequently $\omega'$ factors through the fibre of $\wedge^s_R J$ over the unordered tuple of the singleton positions. On the distinct locus the ordered cover is a free permutation torsor. Equivalently, interpolate at the $s!$ orderings and alternate. The fibre is the tensor product over singletons of $\mathfrak g_R\otimes\mathfrak m_i/\mathfrak m_i^2$ because the ideal $I$ localized at singleton $i$ is its position ideal $\mathfrak m_i$. This description and the colour intertwining use only first derivatives. The representative is independent of the interpolation choice on overlaps. Indeed on this fibre the multiplier of $P$ is one, since only the matching assignment survives. A different such representative of the same class differs by a boundary, which $P$ kills.

### 3.2. Pairs and the degree

The remaining values must lie in $(M')^J$ since $J$ acts trivially on the singleton fibres and on $M$. The pair colours can be tested separately. To isolate a pair, multiply by the product of linear factors vanishing on the other blocks, and invert its values on the two members by interpolation modulo the product of their two linear position ideals in the $\ell$ coordinate. The interpolation requires no division by the difference inside the pair. For example the product of $(t-\ell(z_a))$ over all other sites is a unit modulo $(t-\ell(z_i))(t-\ell(z_j))$ by the cross-block inversions. This yields a polynomial one on the pair and zero on all other sites. Multiply it in turn by each coordinate. Constant actions at that pair force its colour tensor to be the invariant trace tensor. The coordinate actions force both components of $z_i-z_j$ to annihilate the remaining coefficient. Thus for every pair only the simple local cohomology class $[1/((z_i-z_j)_1(z_i-z_j)_2)]$ remains, of degree $-2$. This follows directly by the negative Laurent monomial basis in the independent normal variables. For the singleton colours equivariance leaves a scalar times the identity at each site, with the derivative direction still free.

Altogether the compatible restrictions lie in tensors of first derivative directions at the singletons and the simple classes at the pairs, with coefficients regular on the configuration of distinct block centres. There are no extra denominators globally. Indeed the complement of this configuration has codimension two in affine space and the polynomial ring is normal. Equivalently take the intersection of the separating localizations in its fraction field. In the Čech calculation there are no higher Čech terms contributing to degree $s$ because the Lie cohomology below $s$ vanishes on every intersection. Nonzero homogeneous restrictions thus have degree at least $-s-2p=-m$. All identifications above respect scaling, choosing homogeneous interpolation factors of total degree zero. The bounded filtration gives the absolute assertion. For relative cohomology the lowest nonzero group survives to absolute cohomology by the split-extension argument of relative.md Lemma 5. At degree $m$ all lower relative rows vanish, so this also gives the degree bound. Symmetrization is a direct summand. This proves (2).

## 4. Removing the obstructions

The first remaining defect $[d,L]_j$ after solving lower equations has three ghosts, $j$ even derivatives and derivative shift $2+2j$. It is $D_0$-closed by $D^2=0$. For $j>3$ apply the first part of (2). At $j=3$ apply its second part since $8>3$. A primitive gives the next correction with the opposite sign. For two extensions their first difference has two ghosts, so the same argument removes differences from $j=2$ onwards, using $6>2$ at equality. In the comparison subtract the **full** $D$ of each primitive before proceeding.

For the square homotopy the corresponding defect $\{d,H\}-L^2$ is $D$-closed by the equation on $L$. At order $j$ it has four ghosts, $j$ even derivatives and derivative shift $4+2j$. At $j=4$ use $12>4$, and above that use the strict vanishing. Differences have three ghosts and are removable from $j=3$ onwards. Projection to the indicated grades and scalar rotations commutes with $D_0$. For either induction, on a fixed word there are only finitely many steps because each order consumes that many even letters.

This leaves finitely many **orders**, potentially infinitely many jet equations. In particular the small calculation with $B$ and $X$ establishes the secondary normalization under its hypotheses independently of whether there is a global pure-coefficient homotopy. None of these arguments proves a microscopic BV measure identity or an instanton amplitude.

## 5. Small checks

[The finite tests](test_pure.py) compute the trace Casimir on all three colour generators, check the distinct-site multiplier and its fibre normalization, and enumerate the edge-count possibilities of a pure-left component. These test the indicated formulas. They do not check the infinite-dimensional cohomology argument.
