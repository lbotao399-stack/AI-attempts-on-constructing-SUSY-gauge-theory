# At a point and on a time line, with energy loss given by the weight

## 1. Results

Work with [Sparse insertions](simple_sparse.md), [Translations](simple_translations.md), [Charges](simple_charges.md) and [Completed products](simple_completion.md), including the selection of zero vacuum energy there. We use the reflection convention and slab argument of [Operators](../overlap_schedule_operators_dec26.md) sections 1–4 at the parent revision of Start. Write $\mathcal H$ for the common Hilbert space and $H,\mathbf P$ for the translation generators. Write
$$
     \mathcal D_\infty=\bigcap_{k\ge 0}D((1+H)^k),\qquad
     \|\psi\|_k=\|(1+H)^k\psi\| .
$$
Take $V$ a centered local field label of top $w$ in the separated quotient, allowing derivative labels. Any finite list of tops is allowed. With fixed coordinates and **any** $\eta>0$ we obtain a form $\phi_V(0)$ at a spacetime point, such that
$$
               \boxed{\ \|e^{-hH}\phi_V(0)e^{-hH}\|
                        \le C_\eta |V|\, h^{-w-\eta}\ }
                                    \qquad(0<h\le1).                \tag{1}
$$
The same holds at every translated real point. This includes parity-odd fields. It gives a loss of just $w+\eta$ on passing to operators smeared in **real time**. For $k\ge0$, some integer $N$ depending on $k,w,\eta$, and $f\in\mathcal S(\mathbb R^4)$, we have
$$
 \begin{split}
      \phi_V(f)&=\int f(t,\mathbf x)\,e^{itH-i\mathbf x\cdot\mathbf P}
              \phi_V(0)e^{-itH+i\mathbf x\cdot\mathbf P}\,dt\,d\mathbf x,\\
      \|\phi_V(f)\psi\|_k
          &\le C_{k,\eta}|V|\big(\|f\|_{L^1}+\|\partial_t^N f\|_{L^1}\big)
                                               \|\psi\|_{k+w+\eta}. \tag{2}
 \end{split}
$$
The same assertion holds with $f(t,\mathbf x)d\mathbf x$ replaced by a smooth compactly time-supported linear combination of fixed finite spatial measures, using their variation and time derivatives. In particular it holds at a **fixed spatial point**. Neither (1) nor (2) asserts the existence of an operator at one instant acting on the vacuum without any energy cutoff.

## 2. Slabs of shrinking spatial radius

Take $\epsilon=1/(2m)$, $m$ an integer large enough. For a shape $f$ supported in
$(1/4,3/4)\times(-1/8,1/8)^3$ and $f_\epsilon(x)=f(x/\epsilon)$ in the order time, space, put
$$
         A_\epsilon(f)[F]=[\overline O(V;f_\epsilon)
                                     T_{\epsilon e_4} F].
$$
First use the span of disjoint words in positive time with test functions. This is dense. By antilinear reflection reversing all factors, the adjoint form on that domain is the insertion of the reflected label and conjugate test reflected about the slab center, followed again by $T_{\epsilon e_4}$. This proves descent to the positive quotient and invariance of the domain. Indeed on the representative space a word of norm zero pairs to zero with the reflected-adjoint image of every word. No parity sign is introduced when reversing the whole list.

On this domain with the indicated adjoint restriction put $B=A_\epsilon(f)^* A_\epsilon(f)$. For $n$ a power of two, iterated Cauchy–Schwarz yields
$$
  \|A_\epsilon(f)\psi\|^2
            \le \|\psi\|^{2-2/n}\langle\psi,B^n\psi\rangle^{1/n}.
                                                                    \tag{3}
$$
Between the reflected left end and the right end translated by $2n\epsilon$ there are $2n$ slabs, alternating with their adjoints. Take the ends as finite linear combinations of words with at most $l$ factors. By a fixed partition of unity split their supports into cubes of side $\rho\ll\epsilon/(1+l)$, smaller than a quarter of any internal separation. There is a grid of side $1/2$ keeping these small pieces at distance $\rho$ from its faces and all the slab fields at distance $\epsilon/8$. In time take the offsets within $\epsilon/8$ of $\epsilon\mathbb Z$, of total measure $1/8$ modulo $1/2$. In space avoid a fixed small enlargement of the spatial projection of the slab column. Each of the $2l$ other pieces removes at most $3\rho$ of length per coordinate. This is the grid choice of Operators section 3.

In a pure column cell the marks now satisfy Sparse insertions with $b=1$. The cell and its reflected filling have this packing with absolute constants. The other cells containing end pieces are bounded in number by $2l$, and contain at most $2l+2+1/(2\epsilon)$ fields per cell. Apply the separate fixed cell bounds there. Internal distances to the column are bounded below in terms of $\epsilon$ by the end margins. Thus the rightmost factor before the root in (3) is bounded by
$$
             C_{\psi,V,f,\epsilon}\, C^{4n\epsilon+2}
                 \left(C_\eta |V|\,\|f\|_{C^J}\,
                                    \epsilon^{4-w-\eta}\right)^{2n}.
$$
The dependence on $n$ in the cell count comes from the total height of the column. For nonzero shape and label the finite number of column factors placed instead in end cells is allowed for by the prefactor. Sending $n$ to infinity gives the bounded operator estimate
$$
        \|A_\epsilon(f)\|\le C_\eta |V|\,\|f\|_{C^J}\,
                                              \epsilon^{4-w-\eta}.  \tag{4}
$$
The bound also holds for a translate in the spatial coordinates by unitarity. It is essential that $J$ in (4) depends only on the top, and that the other fields on the domain did not enter its value.

## 3. Removing all four smearings

Use both heat factors, putting $B_\epsilon(f)=e^{-\epsilon H/2}A_\epsilon(f)e^{-\epsilon H/2}$. Against two disjoint positive-time words $\psi',\psi$, the pointwise density $b_\epsilon(y)$ on the shape box of the distribution $B_\epsilon$ is
$$
 \langle\psi',b_\epsilon(y)\psi\rangle
    =\epsilon^4\omega_\infty\left(
       (\mathbf\Theta F')\,
       V(\epsilon/2+\epsilon y_4,\epsilon\mathbf y)\,
       T_{2\epsilon e_4} F\right).
$$
This scalar function is smooth by [Smoothness](simple_smooth.md) and Translations section 5. We claim a bounded continuous **operator** density near $y=(1/2,0)$ with the same bound as (4) without $\|f\|_{C^J}$. In fact, a shape translation by $v$ acts, near zero, by sandwiching $A_\epsilon(f)$ with
$$
       e^{-\epsilon(1/2+v_4)H-i\epsilon\mathbf v\cdot\mathbf P},
       \qquad
       e^{-\epsilon(1/2-v_4)H+i\epsilon\mathbf v\cdot\mathbf P}.
$$
Check by translating the word before the insertion and the entire result after it, then by density. The map is smooth in operator norm by the cone $|\mathbf P|\le H$. Differentiation gives the estimate for all $\beta$
$$
     \|B_\epsilon(\partial_y^\beta f)\|
            \le C_{\eta,\beta}|V|\epsilon^{4-w-\eta}\|f\|_{C^J},     \tag{5}
$$
with **no** increase of $J$. Every generator comes with $\epsilon$ and is bounded by the external heat in this product.

On a fixed cube of period two multiply the density by a smooth cutoff $\chi$ supported in the shape box and identically one near its center. The Fourier coefficient at $k\in\mathbb Z^4$ is, up to normalization, $B_\epsilon(\chi e^{-i\pi k\cdot y})$. Integrate by parts using (5). More explicitly, in a coordinate of maximal $|k_\mu|$, write $\chi\,\partial_\mu^p e^{-i\pi k\cdot y}$ as the sum of
$(-1)^l\binom pl\partial_\mu^{p-l}((\partial_\mu^l\chi)e^{-i\pi k\cdot y})$.
This bounds the coefficient by $C_p|V|\epsilon^{4-w-\eta}(1+|k|)^{J-p}$. For $p>J+4$ the sum converges in operator norm. Taking larger $p$ gives all derivatives. On the dense domain the resulting density agrees with the scalar function by uniqueness.

It follows that $C_\epsilon=\epsilon^{-4}b_\epsilon(1/2,0)$ is bounded by $C_\eta|V|\epsilon^{-w-\eta}$. On comparing the expressions between words, for $0<\epsilon'<\epsilon$ from this sequence one has
$$
      C_\epsilon=e^{-(\epsilon-\epsilon')H} C_{\epsilon'}
                                          e^{-(\epsilon-\epsilon')H}. \tag{6}
$$
This defines $\phi_V(0)$ as a form on the union of the heat ranges, since each $e^{-hH}$ is injective. To bound the sandwich at an arbitrary small $h$ take $\epsilon\le h$ within a factor two and use (6). For the remaining $h$ use one such fixed heat time. This proves (1). Comparing on words also proves uniqueness, independence of the representative of $V$, and the adjoint relation $\phi_V(0)^*=\phi_{\theta V}(0)$ as forms. Here $\theta$ is the antilinear reflection on the labels. The initial comparison gives, whenever the two words have positive time margin greater than $|s|$,
$$
  \omega_\infty((\mathbf\Theta F')\,V(s,\mathbf x)\,F)
   =\langle[F'], e^{-sH-i\mathbf x\cdot\mathbf P}
               \phi_V(0)e^{sH+i\mathbf x\cdot\mathbf P}[F]\rangle.   \tag{7}
$$
For arbitrary margins use (6) at a smaller time and translate each word to leave that amount of heat at the insertion. Exponentials of positive $H$ in this formula always act on vectors with that much heat to spare.

## 4. Real-time operators

Use $E_m=\mathbf1_{[2^m,2^{m+1})}(1+H)$, $m\ge0$. Write $\sigma=w+\eta$. With $R=2^{\max(m,n)}$, (1) at $h=1/R$ yields
$$
           \|E_m\phi_V(0)E_n\|\le C |V| R^\sigma .                    \tag{8}
$$
Indeed the inverse heat factors on the bands have norms at most $e^2$. The corresponding bound for the integral in (2) is the same times $\|f\|_1$, by real unitarity. All matrix elements in these bands make ordinary norm integrals on the bounded spectral subspaces.

If $m\ge n+2$ the commutator $X\mapsto H_mX-XH_n$ between the bands has inverse
$$
        Y\longmapsto\int_0^\infty e^{-sH_m}Y e^{sH_n}\,ds
$$
of norm at most $2/R$, by the spectral gap between these **bands**. Here $H_m=H|_{E_m\mathcal H}$. For $n\ge m+2$ reverse the exponents and take a minus sign. Integrate by parts in $t$ a total of $N$ times on the bounded subspaces and invert each commutator. This gives
$$
  \|E_m\phi_V(f)E_n\|
          \le C_N |V| R^{\sigma-N}\|\partial_t^N f\|_1
                                      \qquad(|m-n|\ge2).            \tag{9}
$$
These steps also hold for the spatial measures in section 1.

Apply the two estimates to $(1+H)^k\phi_V(f)(1+H)^{-k-\sigma}$. In the three central bands the extra weights cost at most $C_{k,\sigma}R^{-\sigma}$, in the others at most $C_k R^k$. Take $N>k+\sigma+1$. The off-center bounds sum absolutely over $m,n$ since at most $2j+1$ pairs have $\max(m,n)=j$. The central band operators have norm bounded by three times the uniform block bound. This proves (2), including convergence on the indicated domains by spectral truncation. It gives a common continuous map of $\mathcal D_\infty$ to itself, with adjoint restriction $\phi_{\theta V}(\bar f)$. Thus all the smeared operators are closable. A singleton unit can be included by integration.

One consequence is a strong restriction to time lines. Let $\rho_\epsilon$ be a compact smooth spatial approximate identity with bounded $L^1$ norm and let $h(t)\in C_c^\infty$. The operators $\phi_V(h\otimes\rho_\epsilon(\cdot-\mathbf x))$ tend to $\phi_V(h\otimes\delta_{\mathbf x})$ on $\mathcal D_\infty$ in **every** energy norm. This follows by norm convergence on each finite set of bands, the summable bound (9) and the uniform three-band estimate on the tail of a given vector. Products of any fixed length converge there as well, by (2) at higher orders and telescoping. The argument works without any choice of a coincident Euclidean extension.

## 5. Global charge commutators

Use $Q_\alpha$ of Charges (2) and $\overline Q_{\dot\alpha}=-(S^{-1})_{\dot\alpha\alpha}Q_\alpha^*$ with the spin identification there. For either generator $Q$ let $q$ denote its local action from Flux and Charges. On $\mathcal D_\infty$,
$$
        Q\phi_V(f)-(-1)^{|V|}\phi_V(f) Q=\phi_{qV}(f).              \tag{10}
$$
To see this first use the slab with a positive margin. The action of $Q$ on the class made by the insertion followed by the translated word is exactly the two terms of the graded derivation on the disjoint domain. This holds also for the right-handed action by the indicated identification of the adjoint. With external heats the equality extends to every pair of Hilbert vectors, since $Q$ and $Q^*$ commute with the heat and are bounded after a positive heat. Section 3 applies to the input and output, leaving half the external heat for these charge bounds. Hence the same identity holds on point forms with any positive heat on the two sides. On the spectral bands, $Q$ and its adjoint are bounded and commute with both the spectral projections and translations. Remove the heats on the bands, translate in real time and integrate. Equation (2) and the charge bound $\|Q\psi\|_k\le C\|\psi\|_{k+1/2}$ now give (10), including on the time lines. This proof uses only the fixed number of degrees needed for $V$ and $qV$.

Differentiating (7) gives the continuation $\partial_4=i\partial_t$ on the physical derivative fields. The mixed supercharge bracket on (10) therefore acts by the spacetime translation derivative in the continued convention. The field of $qV$ can include derivative terms. A condition on constant spinor ghosts that killed the mixed products would hide this property.

## 6. Checks and scope

[The band and scaling checks](check_simple_operators.py) exercise the Fourier removal, the norm estimate and the translation and charge conventions. The result is conditional on the specified interacting construction and the same scale choices. It does not bound renormalization coefficients uniformly in the number of fields at *one* coincident point. It controls any **fixed** local field through its own weight. In particular estimates (1) and (2) need no value assigned to a product of two currents at exactly the same spacetime argument.
