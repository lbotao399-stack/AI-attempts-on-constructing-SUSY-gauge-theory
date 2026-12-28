# An exact norm of all local Majorana coefficients from one mass polynomial

We work first at **fixed** gauge links. A local positive-mass coefficient controls arbitrary fermion insertions on its support, including at a zero of the massless Pfaffian. There is an identity of polynomials with one independent variable per quaternionic line. It also gives a way of turning convergence of invariant first moments into total variation for fermionic insertions against unrestricted link tests.

## 1. Fixing the conventions

Take any finite collection of real overlap blocks of [Regulator](regulator.md), or just the following algebraic data. Work in a paired orthonormal basis of the one-particle space. The spin conjugation is $J$ followed by complex conjugation, of square $-1$, with
$$
    J_{\{a\}}=\begin{pmatrix}0&1\\-1&0\end{pmatrix}
$$
on each pair $a=(a_1,a_2)$. Both $P_+$ and the occupied projection $\Pi$ commute with the conjugation. The pairs respect $P_+$ but need not respect $\Pi$. Write $A$ for the set of plus pairs and $D_-$ for the set of minus pairs, and $\Gamma=2P_+-1$, $C=-J\Gamma$. Let $V$ have the orthonormal columns $(u,-J\bar u)$ of the occupied space, arranged pair by pair. The ket $\Psi$ is their exterior product and $\Omega_+$ fills the pairs of $A$. We allow **every** even rank of $\Pi$. For a real representation one can take
$$
           \Pi=(1+\operatorname{sign}H)/2,\qquad
           D=P_+\Pi+(1-P_+)(1-\Pi) .
$$
In the notation of [Words (1)–(5)](../overlap_occupied_words_dec24.md) use
$$
        X=P_+J a^\dagger+(1-P_+)a,\qquad
        \phi_I=\langle\Omega_+,X_{i_1}\cdots X_{i_k}\Psi\rangle,     \tag{1}
$$
where $I$ is an increasing subset of individual slots. The ordering puts each pair consecutively. These are **source-order** coefficients. For centered fields $L=\lambda+\chi$ the corresponding field-order value is $i^k\phi_I$. Odd coefficients vanish. In particular the vacuum is $\phi_\varnothing\ge0$ with the orientation of Regulator. The massless words in the uncentered variables are obtained by the local exponential in Words (2), so the centered list includes them as fixed linear combinations on the same sites.

Use one commuting variable $z_a$ per pair, let $Z$ be the diagonal matrix of these numbers repeated twice, and set
$$
       B(z)=\langle\Omega_+,\exp(-X^T C Z X/2)\Psi\rangle .
                                                                    \tag{2}
$$
For a common site profile this is the mass polynomial of Words (4), including all contact factors. In field order its insertion is $\exp(L^TC Z L/2)$. The $X$ in (1) are exterior-space operators, distinct from the independent algebraic auxiliary $\chi$. Neither the conditional massless propagator nor a choice of its inverse occurs in (1)–(2).

## 2. The identity

For a set $J_0$ of pairs write $\widehat J_0$ for its slots, and let
$$
       S(J_0)=(A\setminus J_0)\cup(D_-\cap J_0).
$$
These are the pairs originally filled if exactly the pairs $J_0$ are flipped. For a subset $S$ of pairs write $V_S$ for the submatrix of all their rows, in pair order. A determinant in which the number of rows is wrong is defined to be zero. Then
$$
 \begin{split}
       B(z)&=\sum_{J_0} b_{J_0}\prod_{a\in J_0} z_a,\qquad
       b_{J_0}=(-1)^{|D_-\cap J_0|}\phi_{\widehat J_0}
                        =\det V_{S(J_0)}\ \ge0,\\[2mm]
       \boxed{\displaystyle B(z)^2
                =\sum_{I}|\phi_I|^2\prod_{i\in I}z_{\operatorname{pair}(i)} .}
 \end{split}                                                       \tag{3}
$$
This holds as a polynomial identity, with the conjugate on coefficients only. No conjugation of a variable is intended. There is no absolute value on the left.

**Proof of the coefficients.** In a plus pair the operation in the exponential is $z_a X_{a_1} X_{a_2}=z_a a^\dagger_{a_1}a^\dagger_{a_2}$. In a minus pair it is $-z_a X_{a_1} X_{a_2}=-z_a a_{a_1}a_{a_2}$. This latter operator removes a filled pair with coefficient $+z_a$. The pair operations commute with one another. The exterior expansion therefore selects the indicated square minor. Its rows and columns are paired, so the square matrix commutes with the quaternionic structure. Its nonreal eigenvalues occur together with their conjugates, and every real generalized eigenspace has even complex dimension. Thus its determinant is nonnegative, also when the matrix is singular. The empty determinant is one. This proves the first line, including the sign in the minus block.

**Proof of the squared norm.** For an arbitrary slot set $I$ the modulus of $\phi_I$ is the modulus of a possibly unpaired minor, on the slots
$$
       T(I)=(\widehat A\setminus\operatorname{mate}(I\cap\widehat A))
                                            \cup(I\cap\widehat D_-).
$$
Indeed a plus $X$ creates in the opposite slot of its pair. A minus $X$ removes in its own slot. This correspondence is a bijection on all subsets of slots. First take strictly positive $z_a$ and put $W_a=z_a^{-1}$ on plus pairs and $W_a=z_a$ on minus pairs. Let $W$ have these entries, repeated twice. Ordinary complex Cauchy–Binet gives
$$
       \sum_I|\phi_I|^2\prod_{i\in I}z_{\operatorname{pair}(i)}
                  =\Big(\prod_{a\in A}z_a^2\Big)\det(V^\dagger W V). \tag{4}
$$
For the square root use the skew matrix $V^T J W V$. If $J_{\rm col}$ is the same direct sum of pair matrices on the columns, $J V=\bar V J_{\rm col}$, whence
$$
       V^T J W V=(V^\dagger W V)^T J_{\rm col} .
$$
Its Pfaffian is the sum of the maximal minors of $V$ times the corresponding principal Pfaffians of $J W$. This follows by raising the two-form to its top exterior power and dividing by the factorial. Those principal Pfaffians vanish except on complete pairs, where they are $\prod_{a\in S}W_a$. Consequently
$$
       \Big(\prod_{a\in A}z_a\Big)\operatorname{Pf}(V^T J W V)=B(z).
$$
Squaring and using $\det J_{\rm col}=1$ proves (3). Polynomial continuation removes the positivity restriction and all apparent negative powers. In particular (3) holds when some variables vanish, when there are excess or missing occupied pairs and when all the selected coefficients vanish.

## 3. Local and mixed consequences

For a set $E$ of pairs, let $\phi[E]$ be the vector of **all** coefficients on its slots, including the vacuum coordinate. Define $B_E=B(1_E)$. Then
$$
         \|\phi[E]\|_2=B_E,\qquad
         0\le\phi_\varnothing\le B_E\le B_{\rm all}=1.              \tag{5}
$$
The last equality follows from (4) at one. More generally taking $z_a=t$ on $E$, zero elsewhere, gives the norm of $(t^{|I|/2}\phi_I)_{I\subset\widehat E}$ for $t\ge0$. If $A_2$ and $A_1$ are disjoint sets of pairs, comparison of the coefficients with exponents two and one, respectively, gives the exact partial sum
$$
   \sum_{\substack{I\text{ uses both slots on }A_2,\\
              \text{one on }A_1,\ \text{none elsewhere}}}|\phi_I|^2
              =\sum_{J_1\subset A_1} b_{A_2\cup J_1}
                                  b_{A_2\cup(A_1\setminus J_1)} .    \tag{6}
$$
For example with only one pair touched once the right side vanishes by rank. For two touched once, the mixed terms in (6) have to respect the same occupied rank in *both* factors. A doubled slot is never a possible insertion.

Let $d\mu$ be any finite positive gauge weight (also allowing probability kernels on additional data), $\mathcal Z=\int\phi_\varnothing d\mu>0$. In Euclidean coefficient norm the total variation of the centered vector measure is exactly
$$
         \left\|\frac{\phi[E]\,d\mu}{\mathcal Z}\right\|_{\rm var}
                     =\frac{\int B_E\,d\mu}{\mathcal Z}.              \tag{7}
$$
This is the variation norm of a vector measure, with **no** factor $1/2$. The $B_E$ in (7) is the sum of at most $2^{|E|}$ *signed source entries with fixed signs*, with each such summand nonnegative. One may take all pairs of each of a set of sites. The mass insertion and the norm are then gauge invariant. The formula persists in any gauge depending on the links, as long as the slot change is unitary and preserves each selected site and its paired structure. It thus bounds arbitrary measurable coefficients on the full history by a single scalar observable. A fixed $k$-letter word of row combinations costs in addition at most the product of their Euclidean norms by the exterior Hadamard inequality. For raw spinors apply the contact transformation above first. This has finite operator norm on each fixed site list.

There is also a probability interpretation at fixed links. Choose the occupied **pairs** $S$ with probability $\det V_S$. This is a probability distribution by $B_{\rm all}=1$. The set $J_0$ of flips then has generating function $B(z)$. Two independent draws of these *pairs*, followed by summing their flip indicators, have exactly the same law as the counts of flipped slots grouped into pairs in the **complex** occupied minor process $|\det V_T|^2$. In particular the doubled process keeps singly occupied pairs in that latter law. Conditioning on no flips off $E$ is legitimate only for $B_E>0$. This interpretation uses the same paired-minor expansion as the [position law on a zero-mode space](simple_chiral.md).

## 4. How a first moment controls total variation

Here is a useful consequence of the **equality** in (5). All vectors can first be transformed by a selected site gauge, for example by tree transport to a common root. Write
$$
           v=\phi[E],\qquad \nu=d\mu/\mathcal Z,\qquad p=v_\varnothing .
$$
Let $v_*$ be any candidate comparison vector with vacuum coordinate one satisfying the same norm identity
$$
       \|v_*\|_2=\sum_{J_0\subset E}(-1)^{|D_-\cap J_0|}
                                                (v_*)_{\widehat J_0}.
$$
A normalized free centered vector, including a limit of free tori, is such a vector. With $e_*=v_*/\|v_*\|_2$ one has
$$
 \begin{split}
  \int\|v-pv_*\|_2\,d\nu
     &\le(1+\|v_*\|_2)
            \sqrt{2\int B_E\,d\nu\
              \left(\int B_E\,d\nu-\operatorname{Re}
                                      \left\langle e_*,\int v\,d\nu\right\rangle
              \right)} .                                           \tag{8}
 \end{split}
$$
In fact $\|v-B_E e_*\|^2=2B_E(B_E-\operatorname{Re}\langle e_*,v\rangle)$. Apply Cauchy–Schwarz. Comparing the vacuum coordinates gives $|B_E/\|v_*\|-p|\le\|v-B_Ee_*\|$, which proves (8).

The difference in parentheses on the right is the real part of a **linear** functional of $\int v\,d\nu-v_*$. Its operator norm is at most $2^{|E|/2}+1$. Thus for a fixed number of sites,
$$
       \left\|\int v\,d\nu-v_*\right\|_2\le\eta\le1
        \quad\Longrightarrow\quad
       \int\|v-pv_*\|_2\,d\nu\le C_E\sqrt\eta                         \tag{9}
$$
with a constant uniform for bounded $\|v_*\|$. It suffices even to prove convergence of the **two** scalar readings on the right of (8). If $v_*$ is a color singlet, these readings are invariant gauge polynomials after transporting all selected rows to a common root. The conclusion then applies to every component of the vector against arbitrary bounded functions of the links. It includes the singular contribution on $p=0$ since that entire part occurs on the left. This implication would not follow just from an upper bound by a different positive mass integral.
