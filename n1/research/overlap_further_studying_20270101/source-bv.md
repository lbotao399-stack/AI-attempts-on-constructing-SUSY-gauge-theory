# BV on the finite space of composite sources

Use the relative jet algebra and realisation $Q(k)=d+kX\lambda$ of [the first lowering map](quantum-q.md). All arguments use complex coefficients with the perturbative and instanton parameters even. This is the odd cotangent construction on the space of **composite insertions**. The microscopic BV action for the gauge fields, its measure and the map from microscopic operators to these insertion coordinates are separate data.

## 1. The exact master equation

Fix $L\ge10$. Let $A$ be the quotient of the algebra of invariants by grades $N>L$, and $I$ its augmentation ideal. Since $d$ preserves $N$ and the lowering term is supported at $N=10$, $Q(k)$ descends to $A$. It kills the unit and preserves $I$. Use the ordinary supercommutative product of jets here. Its role is to parametrize the sources. Multiplication of renormalized coincident fields is not imposed by it.

Let $J=\sum_i j^i e_i$ be an even universal element of $I$, with each source of the same parity as its basis element. Extend odd operators to the coefficient ring by the Koszul rule. Set
\[
          \mathcal R(J)=e^{-J}Q(k)(e^J).
\]
Exponentiation and its inverse logarithm terminate since $I$ is nilpotent. Use coordinates $Z=e^J-1$. In $Z$ coordinates the vector field is linear, with value $Q(k)Z$. Indeed the derivative of the exponential is multiplication by $e^J$. Thus its square is zero. The change of coordinates has Berezinian one, since $e^J-1=J+\cdots$ has strictly lower input grades in the nonlinear terms of each component. The linear odd field has zero divergence with respect to the flat measure, since it exchanges parities and has no diagonal entry. The same holds in $J$ coordinates.

On the odd cotangent space introduce antifields of opposite parity, one for every coordinate. Let $\mathcal S$ be the fibre-linear Hamiltonian of $\mathcal R$, with the convention $(\mathcal S,f)=\mathcal R f$ on base functions. With the BV Laplacian from the flat base density,
\[
            \tfrac12(\mathcal S,\mathcal S)=0,\qquad
            \Delta_{\rm BV}\mathcal S=0.
\]
The first bracket is fibre-linear and its action on all base functions is the square of the vector field. The second identity is the divergence calculation. In particular the quantum master equation with any formal coefficient multiplying this Laplacian holds. The loop dependence already sits in $Q(k)$. The flat-measure identity on the finite source space gives no statement of absence of anomalies on the gauge-field integration cycle.

The construction works for any square-zero operator on a fixed finite centered space preserving that space and killing the unit, once a truncated supercommutative source algebra on it has been chosen. For a general physical filtered charge use its **restriction** to the finite cut. It need not descend through a quotient by higher grades when there are more lowering terms. A master equation on the source space alone cannot determine $k$.

## 2. All arities of the first lowering operation

Before truncation, at each formal source order one may use the connected operations obtained by polarizing
\[
  \mathcal R(J)=\sum_{n\ge0}h^n e^{-J}q_n(e^J)
                 +k e^{-J}X\left(\lambda_0(e^J)+h\lambda_1(e^J)\right).
\]
The two rows are those of (2) in the charge note, with the odd operator sign when external odd coefficients are pulled past them. The output of $q_n$ has at most $n+1$ active letters. In the conjugation by $e^J$ every copy of $J$ not hit cancels against the inverse exponential. Thus the first sum at each fixed $n$ has arity at most $n+1$. This recovers its action on general words by the linear term of the source field.

For the second term take a commuting parameter $u$, an odd parameter $\eta$ and $J=uB+\eta P$, where $B$ is the colour square of the constant even jet. In the exterior algebra of parameters,
\[
           [\mathcal R(J)]_{k\text{ part}}=-k\eta\, e^{-uB} X .
\]
In fact $B^j$ has no ghosts and $B^jP$ for $j>0$ has grade above ten. Only the term $\eta P$ survives in the functional. The sign is the sign for moving the odd operator across $\eta$. This supplies a nonzero term with any given number of spectators once the cut is large enough. Its interpretation is the connected operation for the particular projected differential and the ordinary product in these coordinates. These operations transform with a change of composite coordinates.

## 3. A check on the physical scale of the first drop

Use the analytic and field hypotheses of [the reduction note](reduction.md), [physical.md](../overlap_quantum_supercharge_rigidity_20261229/physical.md) and both bounds of [Ring (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md). Here use the actual field maps at interior level $\ell$, with $M=a_\ell^{-1}$, $\epsilon=1/100$ and $T_\ell$ as in First. Use its component $T_{\ell,1}$ lowering $N$ by four. In each of the reduced source and target blocks $(10,5),(6,2)$ take a unit representative perpendicular to diagonal boundaries in the diagonal kernel, denoted $p_\ell,x_\ell$ respectively. They exist since these two quotient lines have dimension one. Put
\[
           k_\ell=\langle x_\ell,T_{\ell,1}p_\ell\rangle
\]
with inner product linear in the second variable. Square zero takes diagonal cycles to cycles at this first drop and takes boundaries to boundaries. In particular this expression tests a cohomology map, regardless of lower triangular field mixing.

If the physical first arrow vanishes, $k_\ell=0$ exactly at all sufficiently late levels. If nonzero, then for some $0<c\le C$ and all such levels
\[
            cM^{-6-4\epsilon}\le |k_\ell|\le C M^{-6+4\epsilon}.
\]
Indeed the maps $J_{\ell,w}=M^{w-4}I_\ell$ followed or preceded by the free cancellation identifications induce quotient isomorphisms $U_p,U_x$ of norms and inverse norms at most $C M^{2\epsilon}$ as in [physical-test.md §2](physical-test.md). Take the map from reduced to physical coordinates in each case. Naturality at the first drop gives
\[
  U_x[T_{\ell,1}]=\text{phase}\cdot
   M^{-1/2+w_x-w_p}\,d_{\rm phys,1} U_p .
\]
Here $w_x=7$ and $w_p=25/2$. To see the identity, before inserting the powers of $M$ use the filtered chain inclusion of First §2 into the fields and its inverse on cohomology. A lift of the reduced cycle has variation supported four grades lower. Its physical first image is represented by that variation, with the normalization phase and the factor $M^{-1/2}$ from First removed. Lower terms of the lift give precisely the allowed corrections to a representative. This also explains why taking an arbitrary entry of the unprojected charge in a fixed top basis could fail. The two norm bounds prove the claim.

For example, an approximation of the **projected** number with absolute error $o(M^{-6-4\epsilon})$ suffices to distinguish the two alternatives by the scaled magnitude. This is a precision requirement, not an available estimate on the approximating lattice integrals. The scale law fixes no finite normalization of $k$ without $U_p,U_x$.
