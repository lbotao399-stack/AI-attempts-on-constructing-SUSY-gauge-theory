# Nonzero time-slice states and closable scalar and gauge fields

The local limit of [Local heat estimates](heat_local.md) has more than a positive unit vector. Here is a test that also works with an interacting Yukawa Pfaffian of changing phase. Its main ingredients are a boundary representation of multiplication and the **uniform local bounds with insertions across the cut**.

## 1. Results

Keep the fixed-spacing hypotheses of Local heat estimates. Let $\mathcal D$ be the span of the classes of local half-words, allowing polynomial growth with bounded measurable coefficients. Use gauge-invariant words for the physical space. Put the first positive row at time 1, and let $B$ be any finite rectangular set of sites in this row. Write $\varphi$ for the real coordinates of all the scalars of $B$.

1. On the Hilbert space of the selected limiting functional, multiplication of a half-word by any sitewise gauge-invariant polynomial $q(\varphi)$ defines a closable operator on $\mathcal D$. Its adjoint is defined at least on $\mathcal D$. Such operators preserve the domain $\mathcal D$ and give a representation of the polynomial multiplication algebra there. Multiplication here is at the first positive row. We do not assert that a real polynomial at this half-step gives a symmetric operator.
2. Suppose in addition that the scalar weight has some exponential moment $\int e^{\epsilon\|\phi\|}e^{-V_s(\phi)}d^{2n}\phi<\infty$, as for the confining quadratic and positive leading quartic examples. Then **every nonzero invariant scalar polynomial in these real coordinates creates a nonzero state from the vacuum**. In fact any finite independent list has a positive definite reflected Gram matrix. At any nonzero scalar dimension this gives infinitely many independent states by powers of $\|\phi_x\|^2$ at one site. With only the polynomial moment hypothesis there are still infinitely many independent states using bounded functions of that variable.
3. For the gauge action of [Regulator (1)](regulator.md) with a faithful Wilson factor at positive inverse coupling, include all polynomials in the entries of its representation and their conjugates on the tangential links inside $B$. The same operator and non-null conclusions hold for invariant polynomials of all these variables and scalars, identifying polynomials giving the same function. For connected $G$ nonzero means not identically zero on $G^{E(B)}\times\mathbb R^{\dim\varphi}$. On a disconnected group take nonzero on the identity-component link set. With support forcing flat components, this is exact for invariant labels on a contractible box. The extension to the folded product action is given in section 4. In the pure case the extra scalar integrability hypothesis is empty.

These are time-slice statements in the lattice Hilbert space. They do not give a lower bound uniform as the lattice spacing changes or a particle interpretation.

## 2. The scalar boundary operator

Use the entry boundary in [Row transfer](heat_transfer.md), or the original layer construction of [Positivity](heat_positive.md). In the scalar Gram factor choose the symmetric Fock space over the real coordinates complexified. Its coherent vector at $v$ is
$$
           h(v)=e^{-\|v\|^2}\bigoplus_{j\ge0}
                       (\sqrt2 v)^{\otimes j}/\sqrt{j!}.
$$
With $a_i$ the boson annihilations and $N$ the number operator, one has
$$
    a_i h(v)=\sqrt2 v_i h(v),\qquad
   \langle h(v),N^{\underline k}h(w)\rangle
         =(2v\cdot w)^k\,\langle h(v),h(w)\rangle .                 \tag{1}
$$
Here $N^{\underline k}=N(N-1)\cdots(N-k+1)$. On $B$ take the tensor product, with $N_B$ the sum over its sites and scalar channels. The same formula uses the sum of the inner products. Write $V_{\boldsymbol n}(X)$ for the half vector of a word $X$ divided by the square root of the empty integral. One may use the exact ordered heat strings to define this vector at each size: across the cuts take the Duhamel expansion in crossing hops only, as in Row transfer. At the exit use the AP exit channel of Plane, as in Positivity section 2. Coincident times have zero measure. The ordered half strings and their invariant projections give the same Gram factorization as in the layer argument. Its square integrability follows from the simplex factorials and fixed-volume polynomial bounds of Row transfer section 2. Equivalently all the next identities of forms follow first at finite layer count with the fixed scalar boundary and then by taking that count to infinity.

For $q$ gauge invariant the operator $A_q=q(a/\sqrt2)$ commutes with the boundary gauge projection, since the real orthogonal actions on the annihilations transform their eigenvalue coordinates in (1). Consequently
$$
                  V_{\boldsymbol n}(qX)=A_q V_{\boldsymbol n}(X).      \tag{2}
$$
The integrals giving these finite-size vectors are in the domains of every fixed polynomial in the boson operators. This follows from (1), polynomial scalar moments and the bounded norms of the other event factors, or by truncation in boson degree. Let $U_{x,0}$ be the link transporting time 1 to time 0 at the same spatial point. Since $N_B$ commutes with the projection, (1) gives
$$
 \begin{split}
   \langle V_{\boldsymbol n}(Y),N_B^{\underline k}V_{\boldsymbol n}(Y)\rangle
      &=\omega_{\boldsymbol n}\left((\mathcal R Y)
           \left[2\sum_{x\in B}
                \varphi_{x,0}\cdot W(U_{x,0})\varphi_{x,1}\right]^k
                              Y\right).
 \end{split}                                                        \tag{3}
$$
In (3) $W(U)$ means the orthogonal matter representation on the real scalar coordinates. The insertion crosses the entry cut. It is an ordinary local polynomial in a fixed enlarged box and uses no derivative of the gauge density. Local heat estimates bound its expectation uniformly for each fixed $k,Y$. Applying the creation operator estimates on boson degree $j$ gives
$$
     \|A_q^* V_{\boldsymbol n}(Y)\|^2
             \le C_q\langle V_{\boldsymbol n}(Y),
                           (1+N_B)^{\deg q} V_{\boldsymbol n}(Y)\rangle
             \le C_{q,Y}.
$$
Indeed each creation costs at most $\sqrt{j+1}$ at that step. Ordinary powers are finite combinations of the factorial powers in (3).

By (2) and Cauchy–Schwarz this proves, after taking the selected limit,
$$
               |\omega((\mathcal R Y)q X)|
                                   \le C_{q,Y}^{1/2}\|[X]\|          \tag{4}
$$
for **every** finite $X$, with the constant independent of $X$. This shows that multiplication descends to the quotient by zero norm. It shows that every $[Y]$ lies in the adjoint domain and hence proves closability. In detail, if $[X_j]\to0$ and $[qX_j]\to v$, then (4) makes $v$ orthogonal to $\mathcal D$, so $v=0$.

## 3. Separation of scalar states

Suppose $[p]=0$ for an invariant scalar polynomial on the first row. Then $[q p]=0$ for all invariant polynomials on that row by (4). Testing against the empty class gives $\omega(qp)=0$. Allow any polynomial $q$ by averaging it over the independent site gauge transformations, using invariance of $p$ and of the functional. By (1) of Local heat estimates the row marginal $\mu$ in these real scalar coordinates is an absolutely continuous finite complex measure of total mass one. The exponential moment hypothesis with a slightly smaller exponent applies to $p\,d\mu$. Its Fourier transform is analytic on a connected strip about real momentum and all derivatives at the origin vanish. Thus $p\,d\mu=0$ by analytic continuation and Fourier uniqueness. The zero set of a nonzero polynomial in real coordinates has Lebesgue measure zero. This would contradict the normalization. The argument detects every linear combination of the stated polynomials.

Even without an exponential moment, a compactly supported bounded invariant function $p$ of the scalars of $B$ with $p\,d\mu\ne0$ cannot give zero norm. Use the same proof with compact support. The marginal of $\|\phi_x\|^2$ for any one site with at least one complex scalar has a Lebesgue density by radial integration, of integral one. There are infinitely many disjoint bounded sets of positive variation measure on which that marginal is nonzero. Use their indicator functions. If a finite linear combination gave zero norm, the measure multiplied by it would be zero, which forces all coefficients zero by disjointness.

## 4. Tangential gauge fields

For a faithful unitary $L$ of dimension $l$ with inverse Wilson coefficient $\beta>0$, write
$$
       \Xi(U)=\frac{L(U)\oplus\overline{L(U)}}{\sqrt{2l}},
       \qquad \langle\Xi(U),\Xi(V)\rangle
                     =\operatorname{Re}\operatorname{tr}_L(U^{-1}V)/l .
$$
The span has a real form, and both endpoint actions are orthogonal. The gauge Gram vector in [Positive products (2)](simple_positive.md) can be taken as
$$
       k_0(U)\ \otimes\
              \bigoplus_{j\ge0}(\sqrt\beta\,\Xi(U))^{\otimes j}/\sqrt{j!}.
                                                                    \tag{5}
$$
Here $k_0$ is the Gram factor for the positive-type collar, with any scalar constant absorbed. The gauge annihilations divided by $\sqrt\beta$ read the entries of $\Xi$. Linear combinations therefore read all the stated matrix coefficients, including conjugates. Again an invariant polynomial commutes with the site gauge projection and multiplying a word is application of this polynomial in annihilations. Inserting a factorial power of the gauge boson number on one such tangential bond multiplies the crossing plaquette by the ordinary bounded factor
$$
                      (\beta\,\operatorname{Re}\operatorname{tr}_L U_p/l)^k .
$$
Mixed factorial powers with (3) are bounded by Local heat estimates on the enlarged box. This proves (4) for joint gauge and scalar polynomials.

Polynomial separation follows by averaging over site gauges as before. On a compact product of gauge groups the matrix coefficients and their conjugates form a self-conjugate algebra containing constants and separating points by faithfulness. They are dense in continuous functions. For each such polynomial test use scalar Fourier uniqueness as in section 3, then use this density on the links. Thus a null polynomial $p$ must satisfy $p\,d\mu=0$ for the joint marginal of mass one. On a connected group a nonzero function of the stated form is real analytic in the group and scalar coordinates. Its zero set has measure zero. For example the chart statement follows by expanding in one variable, applying induction to a nonzero analytic coefficient in the other variables and Fubini, and using continuation on overlapping charts. This proves the assertion.

On a disconnected group with supported plaquettes in the identity component $H$, any component assignment in the contractible rectangular row box is flat on the support. It can be sent to the identity assignment by vertex gauges in $G$. Values off such assignments have zero marginal, by the finite support test and local total variation. Thus a nonzero invariant function on the identity assignment is analytically nonzero on every assignment carrying mass. Conversely a function zero there vanishes on the support. If the support is enlarged to allow other assignments, one uses instead the condition of being analytically nonzero on a component of the row variables with nonzero marginal.

For the folded action of [Component sum (3)](component_sum.md) one can use (5) separately upstairs on all factors with strictly positive Wilson coefficients. Here are details because the folding changes the boundary kernel. On the cover of $H$ take the tensor product of (5). Project each tangential edge feature onto the invariants of the central kernel $\Gamma$ by averaging edge translations and multiply by $\sqrt{|\Gamma|}$. The inner product is now the folded kernel on $H$. The representation and metric choices make the upper tensor actions covariant also for the finite pinned automorphisms: use the direct sums of matched representations, permute the summands and transport the collar arguments. The kernel on $G$ is the orthogonal direct sum over component cosets, using $h r_f$ as coordinates in each. Left and right translations permute those cosets and act on their $H$ coordinates by translations and the indicated automorphisms. Arbitrary lifts to the cover give the same action on the edge invariant subspace. Use (5) and the associated annihilations on the whole feature factors, which need not be minimal Gram spaces.

Take polynomials in the upper matrix entries, restricted to be invariant under $\Gamma$ on each edge. They descend to $H$ and the edge annihilation polynomial commutes with that projection. One can impose this at polynomial level by averaging. Use a separate polynomial on each component coset, selected by the corresponding orthogonal direct summand. For site gauge invariance of the reading one may also average its operator over the boundary gauge group. On the coherent vectors it reads exactly the averaged function. The total number on the edge is preserved and the adjoint estimate is uniform under these conjugations. Factorial powers of the total number insert on each crossing plaquette the sum over the lifts with each term multiplied by the corresponding power of the sum of the Wilson inner products times their coefficients. This is a bounded smooth **replacement** on that plaquette, covered by Local heat estimates section 3. The proof of (4) therefore still applies. The invariant polynomials separate points downstairs by compact averaging and density upstairs. This proves the assertions for the folded prescription as well.

[The checks](check_heat_scalars.py) test the boundary identities and a reflected scalar Gram matrix in a nontrivial interacting example.
