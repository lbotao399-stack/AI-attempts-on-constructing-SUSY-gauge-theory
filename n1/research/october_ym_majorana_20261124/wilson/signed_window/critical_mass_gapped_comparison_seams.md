# Spin-seam comparison for the locally lifted Wilson determinant

Keep a fixed periodic Wilson gauge field, a mesoscopic box partition and the [constrained open-box mark](critical_mass_quenched_chessboard_review.md) at threshold $b_1/\beta$. Fix $0<b<b_1$ below the coefficient for the chosen finite $\lambda>0$. Write $A$ for $c_1/\beta$ times the projection onto all sites in the marked boxes, scalar in spin and color, with $c_1/2>b_1$. Any prescribed additional boxes can be forced into the same mark set. Use $H=(I+\lambda A)^{-1}A$ and any common real mass $-b/\beta\le m\le0$. For all sixteen spin seams $s,s'\in\{1,-1\}^4$ the corresponding Majorana Pfaffians have the positive orientation and satisfy, uniformly in the field and the additional forced marks,

$$
 \left|\log\frac{\operatorname{Pf}(C(D_{m,s}+H))}
                       {\operatorname{Pf}(C(D_{m,s'}+H))}\right|
        \le C_1\frac{N^4\beta}{N}\exp(-c_2 N/\beta) .                  \tag{1}
$$

The constants depend only on the fixed mass margin and regulator parameters. In particular (1) compares the physical thermal seam with the all-antiperiodic seam on every field where an event is measured, with the same event and forced boxes at both seams. The pure gauge density and Haar integration preserve the two-sided multiplicative estimate for positive integrals over any such event.

**Gap on every field.** Temporarily allow any unitary scalar spin twist $z\in U(1)^4$, multiplying forward hops across a seam by its phase and backward hops by the inverse. The local spectra on simply connected open boxes are invariant under these twists by a sitewise scalar gauge change, including boxes that straddle a seam. Thus the same mark set and its scalar $A,H$ apply to all twists. Write $D=D_{m,z}$, $R=I+\lambda D$, and $W=\operatorname{Re}D-m I$ for the covariant Wilson half-Laplacian with the same twist. Here $W\ge0$, $\operatorname{Re}R\ge(1-\lambda b/\beta)I$, and $\|R\|$ has a constant upper bound. The [contact identity](critical_mass_contact_accretivity.md) gives

$$
 R^*\operatorname{Re}(D R^{-1})R=W+mI+\lambda D^*D .                \tag{2}
$$

For $P$ the marked-site projection, $\|PRu\|^2\ge\|Pu\|^2/2-\lambda^2\|Du\|^2$. Consequently adding $R^* A R$ to (2) gives the lower form

$$
 W+mI+(\lambda-c_1\lambda^2/\beta)D^*D+(c_1/(2\beta))P .
$$

Since $D^*D=D_{0,z}^*D_{0,z}+2mW+m^2 I$, the first and third terms in this lower form dominate $(1-C/\beta)(W+\lambda D_{0,z}^*D_{0,z})$ for large $N$. Dropping cross-box terms gives $W+\lambda D_{0,z}^*D_{0,z}\ge (b_1/\beta)(I-P)$, also with the enlarged mark set. It follows that $R^*\operatorname{Re}(D R^{-1}+A)R\ge c I/\beta$. The bounded $R$ gives $\operatorname{Re}(D R^{-1}+A)\ge c'I/\beta$ directly. Finally

$$
 D R^{-1}+A=(I+\lambda A)(D+H)R^{-1} ,\qquad
 \|(D+H)^{-1}\|\le \|R^{-1}\|\,\|(D R^{-1}+A)^{-1}\|\,\|I+\lambda A\|
                    \le C_0\beta .                                  \tag{3}
$$

Thus every singular energy of $D+H$ lies in $[d,B]$ with $d=(C_0\beta)^{-1}$ and a fixed upper $B$. Equation (3) even covers all complex unitary probe phases, at which only the ordinary determinant is needed. For real seams the matrices in $C(D+H)$ are Majorana skew with the original real orientation. Holding $H$ fixed, increase $m$ to zero using (3), and then to any fixed positive mass by strict accretivity for positive mass. At this endpoint a straight interpolation of the accretive matrix to $I$ preserves invertibility and the Majorana symmetry. The normalized Pfaffian therefore has its positive sign throughout the real mass interval. This argument is fieldwise and includes configurations on which the original unlifted Pfaffian vanishes.

**Trace at two seams.** Set $Q_z=(D_{m,z}+H)^*(D_{m,z}+H)$. Each factor of $Q_z$ traverses at most two elementary steps, with diagonal steps allowed. For every $j$ with $2j<N$ the trace $\operatorname{Tr} Q_z^j$ is independent of $z$. Indeed each term is a closed path on the finite torus of length less than $N$, hence has zero net winding in every coordinate. The scalar spin phases cancel, and the same site-diagonal $H$ occurs along that path at every seam. This argument retains all color matrices in their original order.

Put $q=(B-d)/(B+d)$ and set $x=\tfrac12(B^2+d^2)+\tfrac12(B^2-d^2)\cos\vartheta$. On the common full spectral interval one has

$$
 \log x=2\log[(B+d)/2]+2\sum_{j\ge1\;\mathrm{Fourier\ orders}}
            (-1)^{j+1}\frac{q^j}{j}\cos(j\vartheta) .                 \tag{4}
$$

Indeed $x=((B+d)/2)^2|1+q e^{i\vartheta}|^2$. Since $\cos(j\vartheta)$ is a degree-$j$ polynomial of the affinely rescaled $x$, the truncation at $p=\lfloor(N-1)/2\rfloor$ has identical trace for every $Q_z$. Its uniform error is at most $2q^{p+1}/[(p+1)(1-q)]$. Now $q\le e^{-2d/B}$, $p+1\ge N/2$ and $(1-q)^{-1}=(B+d)/(2d)\le C\beta$. Combining the two trace errors, the physical dimension $12N^4$, and $\log|\det(D+H)|=\operatorname{Tr}\log Q_z/2$ gives the stated bound, up to a fixed constant, for all phase pairs and the absolute determinants. At the sixteen spin seams $\log|\operatorname{Pf}(C(D+H))|=\operatorname{Tr}\log Q_z/4$ up to the common charge-matrix normalization. The positivity proved above completes (1). For $\beta=4\log N/K$ its right side tends to zero faster than every inverse power of $N$.
