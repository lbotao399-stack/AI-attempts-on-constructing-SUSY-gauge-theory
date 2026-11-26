# Full finite-coupling compact quartic: all response pairings and original sources

24 November 2026. Author: GPT-6 Astra Pro, response-pair research agent.
Human operator: Li Botao. [Task 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).
**Reviewed theorem for the complete first compact averaged block.**
The separately attributed AI
[C07 scope review](../extraction/complete_quartic_independent_review.md)
checks the full coefficient, all pairings, marked-source norm, and measure
distinction. It is not external human refereeing or formal verification.

The proof uses the actual first normalized 81-path Wilson block. Its domain
is the complete compact fine field, at the positive coupling/curvature
rectangle of [the actual-law construction](finite_range_whitening_and_actual_law.md).
The coarse field may have arbitrary holonomies; its plaquettes obey the
stated intrinsic small-curvature bound. All finite periodic volumes
compatible with the side-three partition are covered. The mass interval
is \(|m|\le1/2592\), with the original temporal fermion sign.

## 1. Exact complete conditional density and its scalar law

Keep the complete existing fine and retained operators,

\[
 L=D_W(U,m)+Q^\dagger Q,\qquad G=L^{-1},\qquad
 D_{\rm out}=3\mathbf1-3QGQ^\dagger,
 \qquad \mathcal W_f=\operatorname{Pf}(CL)/\operatorname{Pf}C>0.
                                                                  \tag{1}
\]

The exact positive scalar conditional law before retained Majorana
integration is

\[
 d\mu_{\rm av}(U\mid\bar U)=
 \frac{e^{-S_W(U)/g^2}\prod_{\bar e}K(\bar U_{\bar e}\mid U)
                       \mathcal W_f(U)\,dH(U)}
      {\int e^{-S_W(U)/g^2}\prod_{\bar e}K(\bar U_{\bar e}\mid U)
                       \mathcal W_f(U)\,dH(U)}.                    \tag{2}
\]

The complete kernel denominators are inside both integrals. Forest orbit
variables have their exact independent Haar measures, denoted by \(\Omega\)
below. The canonical original source in the forest frame includes its
actual endpoint rotations; write that exact row map as \(F(U,\Omega)\).
The source-normalized conditional density is

\[
\begin{split}
 \frac{\rho(\bar U,\chi,\eta)}{\rho(\bar U,0,0)}
 =\mathbb E_{\mu_{\rm av}\otimes dH(\Omega)}\exp\bigg[
 &-\frac12\chi^TC D_{\rm out}\chi
 +\sqrt3\,\eta^TFGQ^\dagger\chi\\
 &-\frac12\eta^TFGC^{-1}F^T\eta\bigg].
\end{split}                                                       \tag{3}
\]

Every physical source, mixed term, and coincident contact is retained.
The unnormalized density also has its exact factor \(3^{-6V_c}\), which
cancels only in (3). Formula (3) is a complete finite exterior polynomial;
it remains defined at physical or retained zero modes.

At zero original source, its complete fourth density coefficient evaluated
on four full retained spin/color rows \(v_1,\ldots,v_4\) is

\[
 \mathbb E_{\rm av}\!\left[
 (v_1^TC D_{\rm out}v_2)(v_3^TC D_{\rm out}v_4)
 -(v_1^TC D_{\rm out}v_3)(v_2^TC D_{\rm out}v_4)
 +(v_1^TC D_{\rm out}v_4)(v_2^TC D_{\rm out}v_3)\right].       \tag{4}
\]

Factor its complete averaged quadratic Gaussian exactly. The logarithm
exists algebraically because the normalized exterior polynomial has
constant coefficient one. This gives the identity

\[
 \frac{\rho(\bar U,\chi,0)}{\rho(\bar U,0,0)}
 =\exp[-\chi^TC(\mathbb E_{\rm av}D_{\rm out})\chi/2]\,
                         \exp[-\mathcal V_{\ge4}(\chi)].
                                                                  \tag{5}
\]

No physical inverse or integration is replaced by a mean operator in
(5); the second factor contains every induced degree. The full generated
fourth-degree interaction has alternating four-linear coefficient

\[
\begin{split}
 &-\operatorname{Cov}_{\rm av}(v_1^TC D_{\rm out}v_2,
                              v_3^TC D_{\rm out}v_4)\\
 &+\operatorname{Cov}_{\rm av}(v_1^TC D_{\rm out}v_3,
                              v_2^TC D_{\rm out}v_4)\\
 &-\operatorname{Cov}_{\rm av}(v_1^TC D_{\rm out}v_4,
                              v_2^TC D_{\rm out}v_3).
\end{split}                                                       \tag{6}
\]

Covariance is bilinear. Four-row evaluation extracts a coefficient of the
complete polynomial; it does not restrict its integrated fermion space.
The disconnected products in (4) are recorded explicitly. The claimed
rooted connected bound concerns (6), after the exact factorization (5),
not the un-factored disconnected density coefficient.

## 2. Deterministic full response and the new separated covariance

The published complete fine inverse bound is uniform at every compact
field and every coarse background. Put

\[
 M=2592,\qquad \lambda=\frac1{512\cdot2592},\qquad
 A_D=192M^2e^{20\lambda}.
\]

In forest coordinates \(Q\) is constant. Changing a nonforest link changes
both hopping orientations of \(D_W\), with full directional norm at most
four. Consequently the prior full response estimate, with a conservative
conversion from midpoints to initial vertices, is

\[
 \|\partial_e D_{\rm out}(x,y)\|
 \le A_D e^{-\lambda[\operatorname{dist}(x,e)+
                                    \operatorname{dist}(y,e)]}.    \tag{7}
\]

The norm is the operator norm of the full twelve-dimensional spin/color
block; the derivative ranges over every unit Pauli direction. The proof
uses only unitarity, the full lifted gap, and finite cell paths. Thus the
same estimate holds on every real hybrid coordinate configuration in
the replica proof, including real logarithms outside the principal ball:
their exponentials are still compact matrices and the lifted gap is unchanged.

Use \(T_N,B_T,\eta,\kappa,A,B,t_0\) fixed in the actual-law construction,
and write

\[
 \beta=\min\{\lambda,\eta/2\},\qquad t=t_0/A^2.
\]

After the exact change \(u=v+gT_N\phi\), the derivative bound for two
unit retained rows at \(x,y\) becomes

\[
 \|\partial_{\phi_i}(v_x^TC D_{\rm out}v_y)\|
 \le g A_D B_T
         e^{-\beta[\operatorname{dist}(x,i)+
                                  \operatorname{dist}(y,i)]}.     \tag{8}
\]

To verify (8), sum (7) over the full column of \(T_N\) and use

\[
 \operatorname{dist}(x,e)+\operatorname{dist}(y,e)
 \ge\operatorname{dist}(x,i)+\operatorname{dist}(y,i)
                                   -2\operatorname{dist}(i,e),
 \qquad 2\beta\le\eta.
\]

Duhamel differentiation of a real exponential costs at most the norm of
its Lie-algebra increment, even if that increment does not commute with
the existing real logarithm. No scalar color sector is selected.

The actual-law proof gives \(\mathcal S_\kappa\le1/4\), so the replica
covariance bound proves the missing full pair-to-pair estimate:

\[
\begin{split}
 &\left|\operatorname{Cov}_{\rm av}
       (v_x^TC D_{\rm out}v_y,v_z^TC D_{\rm out}v_w)\right|\\
 &\quad\le g^2 C_0\sum_{i,j}
 e^{-\beta[\operatorname{dist}(x,i)+\operatorname{dist}(y,i)]}
 e^{-\kappa\operatorname{dist}(i,j)/2}
 e^{-\beta[\operatorname{dist}(z,j)+\operatorname{dist}(w,j)]}
       \|v_x\|\|v_y\|\|v_z\|\|v_w\|,\\
 &\boxed{C_0=\frac{\sqrt{32B}}{t\sqrt3}A_D^2B_T^2.}
\end{split}                                                       \tag{9}
\]

All constants are independent of finite volume and the chosen compatible
coarse background. The actual compact complement has not been subtracted
as a position-independent error: it enters the bad-ball contribution to
the same exponentially decaying connectivity estimate.

## 3. A fully specified rooted local norm for every four-gluino entry

For four external coarse roots, let \(\ell(x_1,x_2,x_3,x_4)\) be the
minimum number of fine lattice edges in a connected tree containing them;
additional lattice vertices may belong to that tree. Let \(\|\cdot\|_4\)
be the supremum of the absolute four-linear coefficient over four unit
spin/color rows. Choose

\[
 0<\nu<\min\{\beta,\kappa/2\},\qquad
 \gamma=\min\{\beta,\kappa/2\}-\nu,
 \quad
 S_\gamma=\left(\frac{1+e^{-\gamma}}{1-e^{-\gamma}}\right)^4.
\]

The rooted norm sums the full external position kernel, with the first
root fixed and the connecting-tree weight inserted:

\[
 \|\mathcal V_4\|_{\nu,\mathrm{root}}
 =\sup_{x_1}\sum_{x_2,x_3,x_4}
       e^{\nu\ell(x_1,x_2,x_3,x_4)}
                  \|\mathcal V_4(x_1,x_2,x_3,x_4)\|_4.
\]

The five edge lengths in each summand of (9) form a connected network
through \(i,j\); its length is at least \(\ell\). The weighted sum therefore
leaves five decaying kernels with exponent at least \(\gamma\). The three
external coarse sums are bounded by three fine-vertex sums \(S_\gamma\).
Each of the two integrated-link sums costs at most \(4S_\gamma\). The cover
sum bounds every periodic sum, including all small periods. Summing all
three pairings in (6) proves

\[
 \boxed{\|\mathcal V_4\|_{\nu,\mathrm{root}}
                         \le48 C_0 S_\gamma^5 g^2.}          \tag{10}
\]

If the norm instead sums the absolute values of every spin/color tensor
entry at each position, the right side is multiplied by at most \(12^4\).
This is an explicit conversion of a full multilinear norm, not the
replacement of the kernel by a trace or selected contraction.

## 4. All original source types and orbit variables remain controlled

Let \(q_2\) denote the complete quadratic Grassmann expression inside (3).
Its complete connected compact atom representation is supplied by
[global_compact_sources_and_surgery.md](../compact/global_compact_sources_and_surgery.md).
For fixed positive radii \(h,r_{\eta}\) on all retained and original source
generators, denote its explicit rooted coefficient bound by \(J_2\):

\[
\begin{split}
 J_2={}&72h^2\operatorname{root}(D_{\rm out})
 +144\sqrt3\,h r_{\eta}e^{3s}
                          \operatorname{root}(GQ^\dagger)\\
 &+72r_{\eta}^2e^{6s}\operatorname{root}(G).
\end{split}                                                       \tag{11}
\]

Every term uses the full explicit bounds in that source theorem. The
canonical original source rotations are functions of the actual independent
nonroot forest Haar variables. They are retained inside (3). Root frames
remain fixed covariant parameters. A different specified source-row family
may be substituted with its own declared row/column/rooted bounds; no
uniform statement is made for unbounded source rows.

For clarity, a direct fourth-degree bound using (11) requires no positivity
of a source polynomial. Apply the positive scalar replica representation
coefficient by coefficient, and then sum absolute exterior coefficients.
Write \(q_2=\sum_Y q_Y\), where \(Y\) contains every original marked endpoint
and every compact variable of that atom, and

\[
 \sup_x\sum_{Y\ni x}e^{a|Y|}\|q_Y\|_{h,r_{\eta}}\le J_2.       \tag{12}
\]

After the exact finite-range change, its gauge support lies in an
\(R_N+2\) neighborhood of \(Y\); the original orbit variables stay at their
original endpoints. Their combined number is at most \(5b_N|Y|\), and at
a fixed combined root the preimage fine-root count is at most \(b_N\).
Changing one replica coordinate in that support changes the atom by at
most \(2\|q_Y\|_{h,r_{\eta}}\), on every real hybrid configuration.

Orbit variables have no scalar interactions in (2), so their open components
are singletons. The same component-exchange proof therefore gives, for
all gauge and orbit support sites together,

\[
 \|\operatorname{Cov}(q_Y,q_Z)\|_{h,r_{\eta}}
 \le2\|q_Y\|_{h,r_{\eta}}\|q_Z\|_{h,r_{\eta}}
       \sum_{i\in X_Y,j\in X_Z}\mathbb P(i\leftrightarrow j),
 \quad
 \mathbb P(i\leftrightarrow j)\le\frac43e^{-\kappa\operatorname{dist}(i,j)}.
                                                                  \tag{13}
\]

Factor the complete averaged joint quadratic \(e^{\mathbb E q_2}\)
exactly from (3), preserving all original-source contacts. The connected
joint fourth degree is precisely

\[
               [-\log\mathbb E e^{q_2}]_4
                         =-\frac12\sum_{Y,Z}\operatorname{Cov}(q_Y,q_Z).
                                                                  \tag{14}
\]

For its rooted marked coefficient norm, sum the absolute coefficients of
canonically ordered degree-four exterior monomials, each once, with their
positive generator radii. At a fixed fine root include a monomial whenever
at least one of its four actual marked endpoints is that root; then take
the supremum over roots. Insert the same connecting-tree weight among those
four endpoints. This norm includes all retained/original-source choices
and spin/color labels. Choose additionally \(0<\nu<a\) and
\(\nu<\kappa\). The tree may be joined through \(Y,i,j,Z\), giving the
weight bound \(e^{\nu(|Y|+|Z|+2R_N+4+\operatorname{dist}(i,j))}\).
A combined gauge/orbit-site sum is at most

\[
        T_{\kappa-\nu}
           =5\left(\frac{1+e^{-(\kappa-\nu)}}
                         {1-e^{-(\kappa-\nu)}}\right)^4.
\]

Rooting the first mark in either \(Y\) or \(Z\) cancels the factor \(1/2\)
in (14). Sum \(Z\) through its expanded root, then sum \(i\in X_Y\),
and use \(|Y|e^{\nu|Y|}\le e^{a|Y|}/(a-\nu)\). Equations (12)--(13)
prove the fully marked estimate

\[
 \boxed{\bigl\|[-\log\mathbb E e^{q_2}]_4\bigr\|_{
          \nu,\mathrm{root};h,r_{\eta}}
 \le\frac{40}{3}\,
       \frac{b_N^2e^{2\nu(R_N+2)}T_{\kappa-\nu}}{a-\nu}
                                                       J_2^2.}     \tag{15}
\]

Unlike the pure retained-gluino estimate (10), (15) is not asserted to
vanish as \(g^2\): integration of a local orbit-dependent original source
can already have local non-Gaussian coefficients at zero gauge fluctuation.
All such coefficients are included. The exact expression (3) still retains
every higher source degree; (15) is a bound on its specified fourth degree,
not an all-orders post-gauge cluster theorem.

## 5. Physical Pfaffian and scope of the claim

The source-free physical gauge functional after the retained Majorana
integration is a different conditional functional. The exact factorization
is

\[
 \frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}C}
 =3^{-6V_c}\mathcal W_f(U)
                    \frac{\operatorname{Pf}(CD_{\rm out})}{\operatorname{Pf}C}.
                                                                  \tag{16}
\]

Whenever its denominator is nonzero its normalized expectation is

\[
 \frac{\mathbb E_{\rm av}[f\operatorname{Pf}(CD_{\rm out})/\operatorname{Pf}C]}
      {\mathbb E_{\rm av}[\operatorname{Pf}(CD_{\rm out})/\operatorname{Pf}C]}.
                                                                  \tag{17}
\]

The retained Pfaffian is fully present in (16)--(17). We neither assert
positivity of this prescribed-background functional nor transfer (9) to
it by deleting that factor. Formula (2) is the actual positive law required
by the conditional density and generated vertex (3)--(6).

The reviewed C07 conclusion is the complete coefficient (4),
the full finite-coupling rooted quartic bound (10), compatible intrinsic
curved backgrounds and all compact complementary fields, the joint
original-source fourth-degree bound (15), and the exact law distinction
(16)--(17). It does not establish connected activities of every degree,
propagation to an interacting next-step input class, scale accumulation,
the critical mass trajectory, or physical normalized continuum sources.
