# When the one-row transfer is positive

The bond reflection of [Stack positivity](layers_positive.md) supplies a Hermitian transfer. Here we prove positivity of a **single time step** for a class of onsite interactions containing arbitrarily large bare Yukawa couplings with a specified smooth modification at large scalar fields. We give a test of the fixed-row matrix for the unmodified action as well.

## 1. A criterion

At a fixed row of tangential links and scalar values put
$$
 W_s=3-\tfrac12\sum_{i=1}^3(T_i+T_i^\dagger)
          =\tfrac12\sum_{i=1}^3(1-T_i)^\dagger(1-T_i)\ \ge0.
$$
The $T_i$ are the actual transverse Wilson transports, with spin cuts and real color. On color block $a$ put
$$
       h_a=\left(\sum_{j=1}^{m_a}1/r_{a,j}\right)^{-1},
 \qquad \mathcal K=(1-\mathcal M)(1+\mathcal M)^{-1},\qquad
       U=\operatorname{Re}\mathcal K .
$$
In this criterion assume strictly positive steps and $1+\mathcal M$ invertible. The last two matrices are site diagonal on the row. The operator $h$ commutes with $W_s$, but neither is required to commute with $U$. The real part is also the Hermitian part by symmetry of $\mathcal M$. Identities in the two projected spin indices are understood.

**Theorem.** The finite matrix (5) of Stack positivity, before boson integration and gauge projection at this row, is positive semidefinite if and only if
$$
                            h W_s+2U\ \ge 0 .                       \tag{1}
$$
In particular the pointwise condition
$$
                          \|\mathcal M(\phi)\|_{\rm op}\le1         \tag{2}
$$
suffices for a positive one-step transfer on the full box, including zero steps and singular $1+\mathcal M$. It suffices also for the finite-heat transfer of [Row transfer](heat_transfer.md). This is a sufficient condition for the integrated theory. Necessity in (1) refers to the individual matrix at the stated fixed boson data.

## 2. Integrating the two boundary spinors

Hold the layer fields fixed and put $D=\bar b_1+J b_1$ with the first layer of each block. Write $M_\Gamma=P_+\mathcal M+P_-\overline{\mathcal M}$ and define $K_\Gamma$ from $\mathcal K$ likewise. Here $P_\pm$ are chiral projections. Integrate $\eta,\chi$ in Layers (1), including their onsite Yukawa interaction. The matrix before the linear term $-i\eta^TD$ is
$$
          \begin{pmatrix}
             C(1/2+M_\Gamma)& C M_\Gamma\\
             C M_\Gamma     & C(-1+M_\Gamma)
          \end{pmatrix}.
$$
Its inverse restricted to the $\eta,\eta$ block is $-2 K_\Gamma C$. Indeed in a chirality the two-by-two species determinant over commuting blocks, after suppressing $C$, is $-(1+\mathcal M)/2$ or its conjugate. The constant Pfaffian at one site is $4^{-r}|\det(1+\mathcal M)|^2$ with $r$ real colors, as at zero steps in Stack positivity. Completing the square with the positive exponent gives the new layer exponential
$$
                           \exp(D^T C K_\Gamma D).                  \tag{3}
$$
These formulas hold for arbitrary complex symmetric $\mathcal M$ with the inverse above. All polynomially integrated coefficients extend without the inverse.

## 3. Projection on the incoming generators

Use $\Pi_\pm=(1\pm\gamma_4)/2$ and the time frame $R,S$ of Stack positivity. On a row take the independent lower projected letters
$$
           z=(\Pi_- b_j,\Pi_-\bar b_j)_j,\qquad y=\Theta z ,
$$
in a real orthonormal basis. Each pair of lower spin vectors has two components per color. The $y$ span the upper projected letters. For example the reflected components are $-\Gamma\bar b_{j,+}$ and $\Gamma b_{j,+}$ in the negative spin frame, where here the signs on $b$ mean $\gamma_4$ projections. The letters $Z$ of Stack positivity (4) are obtained from $z$ by an invertible real change, triangular in the layers, for strictly positive steps. Thus changing from $Z$ to $z$ gives congruence on the full exterior basis.

Order a top monomial as all $z$ in increasing order followed by $y$ in decreasing order. Its integral is positive one with the original layer orientation. To check, on each layer and color use a basis of $\Pi_-$ and its $\Gamma$ image as the basis of $\Pi_+$. The two real spin frame determinants on $b,\bar b$ multiply to one. The exchange of two-component blocks, the minus on one of these blocks and the reversal of the total multiple of four $y$ letters give no sign. The same is true after permuting the $z$ and hence the $y$ labels together.

In the row exponent after (3) collect terms in $z$ only, their reflections, and the mixed term
$$
                           \sum_{ij} z_i B_{ij} y_j .
$$
Here $B$ is Hermitian. Multiplication of the incoming algebra by the exponential of the $z$-only terms is an invertible triangular change of basis. Its reflected copy does the conjugate change. Thus positivity of (5) of Stack positivity is equivalent to positivity of the form with just the mixed exponential. In a unitary basis diagonalizing $B$ the latter is diagonal on the monomials $z_I$ with entries
$$
                         \prod_{j\notin I}\lambda_j(B)
$$
times a strictly positive common scalar. Indeed expansion uses exactly the complementary $z_j y_j$ pairs in the oriented top monomial. Taking all-but-one subsets detects every negative eigenvalue. This proves the equivalence with $B\ge0$, including zero eigenvalues.

We now compute its form. Write $u_j,v_j$ for the numerical coordinates dual to the lower $b_j,\bar b_j$ in the form, and $J_-$ for $J$ in the lower projected frame. Put $d=v_1+J_-u_1$ blockwise. For clarity allow complex coefficients when testing positivity. The form is
$$
 \begin{aligned}
 \langle z,B z\rangle_{\rm num}
   ={}&2\sum_j r_j\left[
            \|W_s^{1/2}(u_j+u_{j+1})\|^2+
            \|W_s^{1/2}(v_j+v_{j+1})\|^2\right]+2d^\dagger U d.    \tag{4}
 \end{aligned}
$$
The sum is over each block with its own steps. Indeed the onsite $J$ terms in Layers (1) and the adjacent-layer difference preserve the two projections and give only pure terms. In the tangential Wilson kernel, $\Gamma\gamma_i$ commutes with $\gamma_4$, giving pure terms again. The $\Gamma W_s$ term interchanges the projections and gives the two positive mixed forms shown, using $W_s$ real symmetric and the order $z_i y_j$. Finally $\Theta D=S D$. In (3) the $C\Gamma=-J$ part with $\operatorname{Im}\mathcal K$ gives only pure terms. The $C$ part interchanges the projections and gives $2d^\dagger U d$. These calculations include the two species $\bar w,w$ on every layer.

For a prescribed $u_1$ the minimum of $\sum_j r_j\|W_s^{1/2}(u_j+u_{j+1})\|^2$ is $h_a\|W_s^{1/2}u_1\|^2$. This follows from the alternating sum of the successive pair sums being $u_1$, with equality obtained by taking the pair sums equal to $(-1)^{j-1}h_a u_1/r_j$. The last variable $u_{m+1}$ is zero and the change is invertible. The same holds for $v$. At prescribed $d$ split $d$ equally between the two summands to minimize the two first-row costs, since $J_-$ is orthogonal and commutes with $W_s,h$. Thus the minimum in (4) is exactly $d^\dagger(hW_s+2U)d$. This proves (1).

## 4. Consequences and an onsite prescription

The identity
$$
      U=(1+\mathcal M^\dagger)^{-1}
          (1-\mathcal M^\dagger\mathcal M)(1+\mathcal M)^{-1}
$$
gives sufficiency of (2). Use $(1-\epsilon)\mathcal M$ and positive steps tending to the desired steps to include singular boundary cases by continuity of the matrix entries. Integrating against the positive row boson weights, tensoring their rank-one Gram operators and compressing by the gauge projection preserve positivity.

In particular (2) holds for the pure theory. An explicit modified matter theory at arbitrary finite couplings can be made as follows. Fix $0<a<b<1$ and a smooth nonnegative function $f$ on $[0,\infty)$ that equals one up to $a$, vanishes from $b$ on and lies between zero and one. Put
$$
       \mathcal M_{\rm cap}
        =\left[f(t)+(1-f(t))(1+t)^{-1/2}\right]\mathcal M,\qquad
       t=\operatorname{tr}(\mathcal M^\dagger\mathcal M).           \tag{5}
$$
Then $\|\mathcal M_{\rm cap}\|<1$ everywhere. On the transition use $\|\mathcal M\|\le\sqrt t<1$, and beyond it use $\sqrt{t/(1+t)}$. The modification preserves symmetry, gauge covariance and every unitary congruence symmetry of the mass matrix. It agrees **exactly** with the original vertex for $t\le a$. When $\mathcal M(0)=0$ this includes a full neighborhood of the origin. The derivatives have polynomial growth for polynomial input. Use the original scalar stabilizer if desired. The variation of (5) is part of the scalar force and the SUSY breaking. Even agreement of all Taylor coefficients at zero does not establish agreement of nonperturbative limits in a model with large scalar excursions.

For the finite heat lengths first approximate them by $m$ layers with steps $u_a/(2m)$ at fixed transverse box. At every time length $n\ge2$ the unnormalized integral tends to the heat integral by Layers (3)–(5) and bounded convergence of the finitely many spin coefficients with the scalar majorant. Use an even transverse box. The ordinary trace formula works also for **odd** $n\ge3$ in this comparison. Both the finite exterior ordering argument and the ordered event calculation of Row transfer section 2 use the outgoing AP sign and even total event count, independent of the number of rows. The paired orientation agrees since the transverse volume is even.

For each finite stack and each real polynomial $p$ one has $\operatorname{Tr}(\mathsf T^3p(\mathsf T)^2)\ge0$. Passing the finitely many traces to the heat operator gives the same assertion there. For a self-adjoint Hilbert–Schmidt operator the finite measure $\sum_i\lambda_i^2\delta_{\lambda_i}$ is compactly supported. Nonnegativity of the integrals of $x p(x)^2$ excludes negative support by polynomial approximation to a continuous test supported on the negative axis. Thus the finite-heat operator is positive.

On an infinite-volume local limit, a one-step translation between two reflected halves has nonnegative quadratic form. In the finite box one can leave one unmarked row at each of the two cuts and use the positive transfer on each intervening row, between the two half vectors. Equivalently this is reflection in two opposite rows, using tests strictly between those rows. This argument applies to the full finite stack. For fixed heat lengths and physical words, the same finite-box inequalities pass first by the layer approximation and then on the chosen local subsequence. Thus the self-adjoint time shift of [Local limit](heat_local.md) is positive in this class. Its ordinary one-step logarithm defines a positive Hamiltonian on the complement of its kernel in lattice units. No bound on a spectral gap or identification of supersymmetry generators is inferred.

## 5. Why unrestricted masses require care

For example take a single neutral spinor with constant real mass $\mathcal M=2$. In the reduced row with no transverse hops, $W_s=3$, and one step $r_1=1/20$, (1) gives $3/20-2/3<0$. The two lower projected spin directions of $d$ have negative form and there are positive orthogonal directions. Complementary products therefore give negative vectors even in the even exterior sector. One may also keep the three transverse directions at any even sizes in the neutral free example. Since $0\le W_s\le6$, (1) still fails for that step. These examples satisfy bond reflection positivity.

There is a corresponding obstruction at finite heat length without a cap. Keep a finite even transverse box of $B$ sites and a neutral constant mass $M>1$. In the kernel (2) of Row transfer take a single annihilation entry at a fixed site, with $v=(e_1-e_3)/\sqrt2$. The outgoing letter there is $-a^\dagger(Rv)$ and $Rv=(e_1+e_3)/\sqrt2$. At small $u>0$ the one-event to one-event kernel divided by $u$ tends uniformly off the equality set of the times to
$$
               \tfrac12(1-M^2)\,|1+M|^{2(B-1)}<0 .
$$
Indeed the intervening exponentials tend to the identity at fixed row. The two event orders give the same result with the sorting sign, since $v$ and $Rv$ are orthogonal. At the site the two nonzero terms measure the empty plus and minus occupations, giving $-\tfrac12[M(1+M)-(1+M)]$. Other sites supply $|1+M|^2$. A constant time wave function in this channel tests a negative expectation. There is no gauge compression loss in the neutral theory. The case is enough to rule out a general one-step conclusion from bond positivity alone.

[The checks](check_layers_transfer.py) test the form, the single-layer threshold, additional mass blocks and this failure at small heat.
