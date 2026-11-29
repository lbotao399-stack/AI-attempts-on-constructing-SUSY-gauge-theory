# E04: first original-link derivative with every Pfaffian minor retained

The physical source normalization is fixed in
`../exact_blocking.md` and `current_and_ward.md`. The variables below
are all the original compact links, one full original adjoint
Majorana field, and the complete coarse Majorana field. Only the
fine inverse is used; its gap on all compact links is proved in
`../fine/gap_and_locality.md`.

## 1. An identity for ordered finite source coefficients

For a skew matrix `A` on the complete coarse Majorana space, define
the following ordered coefficient by its Berezin integral:

\[
 M_r(A;f_1,\ldots,f_r)=
   \int d_C\chi\,e^{-\chi^TA\chi/2}
                           (f_1\chi)\cdots(f_r\chi).        \tag{1}
\]

The measure is the same oriented measure as in the exact block.
Thus `M_0(A)=Pf(A)/Pf(C)`. Every `M_r` is a finite polynomial in
the entries of `A` and the rows. More explicitly, expand the ordered
row product and sum over every set of its `r` selected positions.
The coefficient for those positions is their row determinant times
the Pfaffian of the complementary skew matrix, with the sign fixed
by moving the selected Grassmann positions into the displayed
order in (1). This is the complete complementary-Pfaffian-minor
formula. It uses no inverse and includes the zero matrix. Odd `r`
coefficients after the final even-dimensional Berezin integration
vanish, but odd conditional polynomials before that integration are
retained in the exact block.

Let `X` be any original-link derivative. Let `e_i` be the row that
reads the `i`th full coarse Grassmann coordinate. Differentiating
the terminating exponential gives exactly

\[
\begin{aligned}
 X M_r(A;f_1,\ldots,f_r)
 ={}&\sum_{s=1}^r M_r(A;f_1,\ldots,Xf_s,\ldots,f_r)\\
    &-\frac12\sum_{i,j}(XA)_{ij}
                  M_{r+2}(A;e_i,e_j,f_1,\ldots,f_r).
\end{aligned}                                                   \tag{2}
\]

The sum over `i,j` is over the full finite site-spin-color space;
its purpose is to display all inserted positions and their sign.
Formula (2) is polynomial at every kernel dimension. The new two
positions are kept before the old ordered rows, as required by
differentiating the action before the source product.

## 2. The actual fine block and its two-source coefficient

Use the covariant 81-site coisometry `Q`, the physical mean
`Q lambda/sqrt(3)`, and precision `3C` from the exact block. The full
matrices and scalar weight are

\[
\begin{aligned}
 L&=D_W(m)+Q^\dagger Q,\qquad G=L^{-1},\\
 D'&=3-3QGQ^\dagger,\qquad A=CD',\\
 w&=3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}.
\end{aligned}                                                   \tag{3}
\]

Each charge matrix in a Pfaffian has the dimension of that
Pfaffian. The `C` in `A` acts on the coarse space. The one in the
denominator of `w` acts on the fine space.

For two original gauge-dependent rows `F_1,F_2`, define their full
conditional contraction and their uncontracted mean rows by

\[
 K_{12}=F_1GC^{-1}F_2^T,\qquad
 r_1=\sqrt3F_1GQ^\dagger,\qquad
 r_2=\sqrt3F_2GQ^\dagger.                                \tag{4}
\]

The original physical ordered two-source coefficient after both
Majorana integrations, still at fixed original gauge links, is

\[
            P_2(U)=w[ K_{12}M_0(A)+M_2(A;r_1,r_2)].       \tag{5}
\]

The plus sign between the contraction and the mean product is the
physical Wick sign for two ordered fields. With odd sources on the
left, their generating exponential instead has quadratic term
`-eta^T F G C^{-1} F^T eta/2`; the coefficient of `eta_1 eta_2`
is minus (5). These are the same convention, because moving the
second odd source past the first physical field gives a minus sign.

Taking `F_1` to be the curvature-current row of (5) in
`current_and_ward.md` and `F_2` to be its spectator row gives exactly
the unnormalized current-source coefficient in E02.

## 3. All differentiated matrices, rows and the lifted scalar weight

The original site frame and charge matrix are fixed. Thus no
unwritten moving-frame term occurs. Every path and field row does
depend on the original links, and their derivatives are

\[
\begin{aligned}
 XL&=XD_W+(XQ^\dagger)Q+Q^\dagger(XQ),\\
 XG&=-G(XL)G,\\
 XD'&=-3\left[(XQ)GQ^\dagger+QG(XQ^\dagger)
                              -QG(XL)GQ^\dagger\right],\\
 XA&=CXD',\\
 Xw&=\frac12 w\operatorname{Tr}[G(XL)],\\
 XK_{12}&=(XF_1)GC^{-1}F_2^T
          -F_1G(XL)GC^{-1}F_2^T
          +F_1GC^{-1}(XF_2)^T,\\
 Xr_s&=\sqrt3\left[(XF_s)GQ^\dagger
          -F_sG(XL)GQ^\dagger+F_sG(XQ^\dagger)\right].
\end{aligned}                                                   \tag{6}
\]

The trace in `Xw` is justified by the nonzero lifted Pfaffian, not
by an inverse of either physical matrix. The normalization
`3^{-6V_c}` has derivative zero and is retained in `w`.

The row of `Q` for a fine site is `1/9` times the adjoint transport
along its fixed forest path to the cell root. In `XQ`, differentiate
every occurrence of the original link on that path. A forward
adjoint factor is replaced by `ad(T_a) Ad(U_e)` and a backward one
by `-Ad(U_e)^{-1} ad(T_a)`, keeping the ordered prefix and suffix.
The same rule differentiates `XD_W` in its two hopping terms.
Curvature rows `XF_s` use the full four clover loops (4) of the
current packet, with the positive and negative link substitutions
of its equation (6). Gauge-dependent smearing rows and any further
covariant average are differentiated by the same product rule.
This specifies every averaging and curvature contribution rather
than keeping the tests artificially constant.

Using (2), the complete derivative of (5) is

\[
\begin{aligned}
 XP_2={}&(Xw)[K_{12}M_0(A)+M_2(A;r_1,r_2)]\\
 &+w\bigg[(XK_{12})M_0(A)
       -\frac12K_{12}\sum_{i,j}(XA)_{ij}M_2(A;e_i,e_j)\\
 &\hspace{16mm}+M_2(A;Xr_1,r_2)+M_2(A;r_1,Xr_2)\\
 &\hspace{16mm}-\frac12\sum_{i,j}(XA)_{ij}
                              M_4(A;e_i,e_j,r_1,r_2)\bigg].
\end{aligned}                                                   \tag{7}
\]

Equation (7) contains every zero-, two- and four-position minor.
No replacement by `Pf(A) A^{-1}` is made, so it remains valid when
the physical Pfaffian or its two-source coefficient vanishes.

For example, on four Grassmann positions take
`A(t)=diag(t J,0 J)`, where
`J=[[0,1],[-1,0]]`, and take rows reading positions three and four.
With `Pf(C)=1` and the orientation of (1),

\[
 M_0(A(t))=0,\qquad M_2(A(t);e_3,e_4)=-t,\qquad
 M_4(A(0);e_1,e_2,e_3,e_4)=1.                           \tag{8}
\]

Thus at corank four a vanishing two-source coefficient has a
nonzero first derivative. The example is a check of the finite
Pfaffian algebra, not an assertion that these four entries are an
isolated physical Wilson sector. It invalidates any derivation that
deletes the last line of (7) on a zero stratum.

### An actual Wilson zero coefficient with a nonzero link derivative

There is also a direct example inside the declared Wilson family,
without invoking a physical zero mode. Set every gauge link to the
identity and choose any `0<m<=1/2592`. Write
`A_0=C D_W(1,m)` on the complete original lattice and
`W_0=Pf(A_0)/Pf(C)>0`. Let `u` be a fixed coordinate spin/color
vector at `x` and `v` one at the adjacent site `x+1`, with different
adjoint colors. Choose the **fixed original source rows**

\[
                    F_1=u^TA_0,\qquad F_2=v^TA_0.         \tag{8a}
\]

The rows are held fixed while the actual links vary. At the identity
the Wilson matrix is color diagonal, so `u^T A_0 v=0`. The exact
two-source coefficient, which is invertible at this positive-mass
base point, gives

\[
 P_2(1)=-W_0 u^TA_0v=0,\qquad
              X P_2(1)=W_0 u^T(XA)v.                     \tag{8b}
\]

Indeed `F_2^T=-A_0v`; differentiating the physical inverse gives
`X A^{-1}=-A^{-1}(XA)A^{-1}`. The scalar Pfaffian derivative
multiplies the zero coefficient, leaving exactly (8b).
This use of an inverse is only a check at this strictly positive
base point; the global formula remains (7).

For a fully numerical spin/color entry use the pinned transfer
basis of `all_slab_majorana_transfer.md`, Section 2: the temporal
gamma matrix is `diag(1,1,-1,-1)`, each spatial gamma matrix has
upper-right block `i sigma_i` and lower-left block `-i sigma_i`,
and `C` has both off-diagonal blocks equal to
`[[0,1],[-1,0]]`. Take the first spin coordinate at both endpoints,
colors one and two, and the left derivative on their spatial
direction-one link in color direction three. Then

\[
 (\operatorname{ad}T_3)_{12}=-1,\qquad
 \left[C\frac{1-\gamma_1}{2}\right]_{11}=\frac i2,
 \qquad u^T(XA)v=\frac i2,
 \qquad XP_2(1)=\frac i2W_0\ne0.                         \tag{8c}
\]

Every original lattice variable occurs in `W_0`. Its exact free
value, with the actual thermal momenta, is

\[
 W_0=\prod_{k}\left[
 \sum_\mu\sin^2 k_\mu+
 \left(m+\sum_\mu(1-\cos k_\mu)\right)^2\right]^3>0,
 \quad
 k_0=\frac{2\pi(n_0+1/2)}{N_t},\qquad
 k_i=\frac{2\pi n_i}{N_s}.                              \tag{8d}
\]

The product covers every allowed momentum in the complete finite
box, including all spin and color multiplicities as displayed.
The source rows are covariant external probes: under a change of
site color frame, carry `A_0,u,v` together and transform each row
contragrediently. Equation (8b) is then the corresponding tensor
coefficient in that frame. It is not an assertion of a nonzero
gauge-averaged colored observable with its sources held in a
different frame. This actual positive-mass example proves that
discarding a source coefficient merely because its value is zero
can lose its original-link response. It does not contradict the
sharper bare-zero-mass kernel statement in the current packet.

## 4. The actual compact Haar identity

The Wilson domain is the entire product of SU(2) groups. The
admissibility collar is identically one, and there is no boundary
term. The fine matrix remains gapped everywhere. Consequently all
terms in (7) are smooth on the full compact domain for the declared
mass interval. Haar invariance gives, for every smooth gauge
coefficient `H(U)`,

\[
 \int dH(U)\,e^{-S_W/g^2}
       \left[X(H P_2)-\frac1{g^2}(XS_W)H P_2\right]=0.    \tag{9}
\]

In particular,

\[
 \int dH(U)\,e^{-S_W/g^2}XP_2
       =\frac1{g^2}\int dH(U)\,e^{-S_W/g^2}(XS_W)P_2.     \tag{10}
\]

Substituting (6) and (7) into (9) is the complete original-link
source-inclusive Haar integration by parts. It includes the lifted
scalar derivative, both physical test-row derivatives, every
covariant-average derivative, and the physical zero-mode minors.
Dividing the integrated identity by the positive physical thermal
partition function gives its normalized version.

The same statement for arbitrary original sources follows from (2)
and the full terminating source exponential in the exact block.
Each derivative inserts two additional physical positions; no
fermion degree is truncated. This is precisely the source transport
needed for (21) of `current_and_ward.md`, even at a scalar zero.

**Scope:** E04 is a first original-link derivative and finite-cutoff
Haar identity on all compact links. It does not assert a volume- or
cutoff-uniform estimate for physical Pfaffian ratios or a
renormalized supersymmetry Ward identity.
