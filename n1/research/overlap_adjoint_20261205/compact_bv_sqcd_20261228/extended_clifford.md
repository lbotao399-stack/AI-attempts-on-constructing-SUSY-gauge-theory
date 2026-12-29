# Six scalar components, sixteen commuting ghosts

This note fixes a common component convention for [the extended abelian charges](extended_abelian.md), [the nonabelian master action](extended_classical.md) and [the compact lattice identity](extended_lattice.md). It is a four-dimensional use of the chiral Clifford algebra in ten dimensions. In particular the internal part of the spinor bilinear can be nonzero even when its four translation components vanish.

## 1. Coordinates and Clifford matrices

Use the explicit four-spin matrices of [the regulator implementation](overlap.py), with $C=-J\Gamma$, $P_\pm=(1\pm\Gamma)/2$. There are four spin columns $\Psi^a$ and four commuting ghost columns $z^a$, $0\le a\le3$. The first spin column is the gluino. For three complex scalars $\phi_i$, $1\le i\le3$, use six coordinates
$$
       X^{0i}=\phi_i/\sqrt2,\qquad
       X^{ij}=\epsilon^{ijk}\bar\phi_k/\sqrt2,\qquad
       X_{ab}=(*X)_{ab}=\tfrac12\epsilon_{abcd}X^{cd}.
$$
Use $\epsilon_{0123}=1$ and increasing pair order for the six independent entries. In particular $\bar X^{ab}=X_{ab}$ on the real contour. For algebraic identities complexify that contour. Put $B_A=(A_\mu,X)$, with vector index $A$ running over the four spacetime slots and then the six increasing pairs. Use inverse metric and metric
$$
             g^{AB}=\operatorname{diag}(I_4,2*),\qquad
             g_{AB}=\operatorname{diag}(I_4,*/2).
$$
Thus $\frac12 g^{IJ}\partial X_I\partial X_J=\sum_i\partial\bar\phi_i\partial\phi_i$ for internal vector indices $I,J$. Here a subscript $I$ on $X_I$ indexes a coordinate of $B$, and upper or lower **flavor pairs** distinguish $X^{ab}$ from $X_{ab}$. Write $E_{ab,I}=\delta_a^c\delta_b^d-\delta_a^d\delta_b^c$ for $I=(c,d)$, so $E_{ab,I}X_I=X^{ab}$.

Define ten symmetric $16\times16$ matrices by four-spin blocks
$$
 \begin{split}
      (\sigma_\mu)_{ab}&=\delta_{ab} C\gamma_\mu,\\
      (\sigma_I)_{ab}&=-i E_{ab,I} C P_+
                                +i(E*)_{ab,I} C P_-,\\
      \widetilde\sigma_4&=\sigma_4,\qquad
      \widetilde\sigma_A=-\sigma_4\sigma_A\sigma_4\quad(A\ne4),\\
      t^{AB}&=\tfrac12(\widetilde\sigma^A\sigma^B
                                            -\widetilde\sigma^B\sigma^A).
 \end{split}                                                       \tag{1}
$$
Raise vector indices by the displayed inverse metric, in particular on both tilded and untilded matrices. No conjugation occurs in the ghost variables. Define
$$
     T_A=z^T\sigma_A,\qquad V^A=z^T\sigma^A z,\qquad
     M(z)=zz^T-\tfrac12 V^A\widetilde\sigma_A.                      \tag{2}
$$
In this note $M$ acts on **spinor antifields**. It is unrelated to the mass matrix of the scalar-dependent vertex.

## 2. The algebra used below

In these explicit coordinates one has
$$
 \begin{aligned}
    \widetilde\sigma_A\sigma_B+\widetilde\sigma_B\sigma_A
           &=2g_{AB}I,\\
   \sum_A\big[(\sigma_A)_{ij}(\sigma^A)_{kl}
             +(\sigma_A)_{ik}(\sigma^A)_{jl}
             +(\sigma_A)_{il}(\sigma^A)_{jk}\big]&=0 .
 \end{aligned}                                                     \tag{3}
$$
For a reproducible entrywise proof use [the matrix definitions](extended_abelian.py) and [the exhaustive check](check_extended_abelian.py). The short loops are as follows, where indices of the ten matrices follow (1). Form the two arrays by the right sides of (1), using the six ascending pairs and the permutation sign on four distinct indices, zero otherwise, for the star matrix. With $0\le i,j,k,l<16$, compute
$$
 D_{ij,kl}=\sum_A(\sigma_A)_{ij}(\sigma^A)_{kl}.
$$
The maximum entry modulus of $D_{ij,kl}+D_{ik,jl}+D_{il,jk}$ is zero over the $16^4$ entries. For each of the $10^2$ ordered pairs, multiply the two indicated matrices and add the reverse product with the tildes still on the left. The maximum absolute residual after subtracting $2g_{AB}I$ is zero over all entries. These tests are exact Gaussian integer operations: the nonzero entries of the lower matrices are units, raising an internal vector index doubles an entry, and $2g_{AB}$ is integral. No tolerance or sampling is used for (3). Transposition gives the reversed Clifford relation.

The formulas needed for closure are
$$
 \begin{aligned}
    V^A\sigma_A z&=0,\qquad V^A V_A=0,\qquad T_A M=0,\\
    T_A\,t^{BC}z&=\delta_A^B V^C-\delta_A^C V^B,\\
    \sum_B t^{AB}z\,T_B&=-V^A I-M\sigma^A .                         \tag{4}
 \end{aligned}
$$
Contract the second line of (3) with three $z$'s for the first identity and with two for $\sum_A\sigma^A z z^T\sigma_A=-V^A\sigma_A/2$. Multiplying by $z^T$ gives nullity. The Clifford relation implies $T_A(V^B\widetilde\sigma_B)=2V_A z^T$, proving $T_A M=0$. To check the second line of (4), symmetrize $\sigma_A\widetilde\sigma^B\sigma^C$ in the spin indices by transposition and use the Clifford relation twice, then antisymmetrize in $B,C$. For the last line write $t^{AB}=\widetilde\sigma^A\sigma^B-g^{AB}I$, insert the two-$z$ contraction and use the Clifford relation. This proves the identities as polynomials for arbitrary commuting spinor ghosts, including polarizations mixing different spinors.

For the first ghost alone $z=(\zeta,0,0,0)$ one gets $V^\mu=\zeta^TC\gamma_\mu\zeta$ and $V^I=0$. On the gluino the matrix $M$ is $(\Gamma\zeta)(\Gamma\zeta)^T$, and on each other spinor it is $-2(\zeta_+\zeta_-^T+\zeta_-\zeta_+^T)$. These are the contact coefficients with canonically scaled fields $\Psi=(\lambda,\psi)/\sqrt2$ and $\zeta=\sqrt2 z_{\rm old}$ of [Maxwell (3)](maxwell.md) and [Free matter (3)](free_matter.md). With all ghosts present one must use the full mixed matrix in (2).

## 3. A rank change on the ghost space

For a nonzero complex commuting spinor the ranks are
$$
 \begin{array}{c|cc}
       &\operatorname{rank}T&\operatorname{rank}M\\ \hline
      V\ne0&9&7\\
      V=0&5&1 .
 \end{array}                                                       \tag{5}
$$
Here $V=0$ means all ten equations, the complex pure-spinor cone. To prove the first row, suppose $c^A\sigma_A z=0$. Then $c\cdot V=0$. The Clifford relation and transpose give
$$
  z^T\sigma_A (d^C\widetilde\sigma_C)\sigma_B z
                     =d_A V_B+d_B V_A-g_{AB}(d\cdot V).
$$
Contract with $c^A$ and choose $d\cdot V=1$. It follows that $c$ is proportional to $V$, which does annihilate $z$. The first rank is nine. The matrix $\widetilde V=V^A\widetilde\sigma_A$ has rank eight. In fact $\Pi=\widetilde V(d^B\sigma_B)/2$ is a projector with image exactly the image of $\widetilde V$, since $\widetilde V(V^B\sigma_B)=0$. Its trace is eight by $\operatorname{tr}(\widetilde\sigma_A\sigma_B)=16g_{AB}$, also directly from (1). Subtraction of a rank-one matrix lowers rank by at most one. Since $TM=0$, the rank of $M$ is exactly seven.

If $V=0$, $M=zz^T$ has rank one and $T^T g^{-1}T=0$ by (3). Thus the image of $T$ is isotropic in ten dimensions and has dimension at most five. The annihilating vectors $c$ in the preceding proof are themselves mutually orthogonal for the bilinear metric by the Clifford relation and $z\ne0$. Their dimension is also at most five. This gives the second row. At zero ghost both matrices vanish. Formula (5) does not identify a rank with a global number of off-shell auxiliaries.

In particular imposing only the four translation bilinears is weaker than this pure-spinor condition. Two different positive Weyl ghost components can give a nonzero internal $V$ and zero spacetime $V$. This becomes a field-dependent gauge transformation in [the nonabelian table](extended_classical.md).
