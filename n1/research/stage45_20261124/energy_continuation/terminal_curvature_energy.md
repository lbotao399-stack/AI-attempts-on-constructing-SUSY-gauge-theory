# Complete terminal curvature and current sources with their energy weight

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Task and immutable input: [work_packet.md](work_packet.md).
Separate AI mathematical review is required.

The existing positive terminal reference admits a uniform bound on the
complete generating polynomial for its actual clover current divided by
the coupling. The proof uses its signed physical normalizer and every
complementary Pfaffian, including singular fibers. It does not bound a
physical current by its compact supremum divided by the coupling.

The source-free interacting remainder has a related sufficient test in
an energy-weighted norm. Its actual output membership is not assumed.
Terminal composite fields and transported original fine fields remain
distinct until their exact dictionary is proved.

## 1. Proved reference input and its full energy moment

Keep all terminal data of
[the reference normalizer](../sources/terminal_reference_normalization.md)
and its
[local upper-bound extension](../sources/terminal_normalizer_local_upper.md).
In their notation, the terminal volume is \(V\), there are \(2n=12V\)
Majorana coordinates, \(d=9V+3\), and
\[
 S_j(U)\ge c_{\rm gauge}S_W(U)\ge0,\qquad
 \|D_j^{\rm cov}(U)+mI\|\le M,\qquad h=M^{-1/2}.
 \tag{1}
\]
All parameters of the scalar function \(S_j\) are held fixed when its
Boltzmann multiplier is varied. The complete Haar contraction of that
proof obeys
\[
 S_j(F_sU)\le S_j(U)/2,\qquad d(F_sU)\ge s^d\,dU .
 \tag{2}
\]
Every holonomy hemisphere and the entire original integration domain
remain. Changing variables only in the image of this injective
contraction gives the exact partition comparison
\[
 \int e^{-S_j/g^2}\,dU
 \ge s^d\int e^{-S_j/(2g^2)}\,dU .
 \tag{3}
\]
The integrands are positive in this scalar comparison. Dividing by
\(Z_{\rm gauge}(g)=\int e^{-S_j/g^2}\,dU\) proves
\[
 \boxed{\displaystyle
 \mathbb E_{S_j,g}\exp\!\left[\frac{S_j}{2g^2}\right]\le s^{-d}.}
 \tag{4}
\]
For every integer \(k\ge1\), maximizing
\(x^{k/2}e^{-x/2}\) on \(x\ge0\) gives its value
\((k/e)^{k/2}\) at \(x=k\). Consequently
\[
 \boxed{\displaystyle
 \mathbb E_{S_j,g}
       \left(\frac{S_W}{g^2}\right)^{k/2}
 \le s^{-d}c_{\rm gauge}^{-k/2}(k/e)^{k/2}.}
 \tag{5}
\]
The zeroth moment is exactly one. Equations (3)--(5) are valid for every
positive \(g\); the signed Majorana normalization below also requires
the explicit interval \(0<g\le g_*\) and
\(|m|\le1/(54N_0^2)\) of the cited theorem.

On that interval the already proved oriented normalizer is
\[
 Z_{\rm ref}\ge zZ_{\rm gauge}>0,\qquad
 z=\tfrac12p_{\rm flat}t^d,\qquad
 A_{\rm terminal}=M^n/z.
 \tag{6}
\]
The canonical positive reference \(S_j^+\) actually satisfies the
hypotheses, by
[the complete Wilson comparison](../compact/positive_reference_wilson_comparison.md).
Thus (4)--(6) have a proved application, uniform in its free-family
depth at the fixed terminal geometry.

## 2. Exact clover and current estimates

Use the source's anti-Hermitian clover and bare spinor current, with the
original color normalization and every output spinor index \(a\):
\[
 \begin{split}
 F_{\mu\nu}(x)
   &=\frac18\sum_{p\in{\rm clover}_{\mu\nu}(x)}
                                      (U_p-U_p^{-1}),\\
 S_\mu(x)
   &=-\gamma^{\rho\sigma}\gamma_\mu
                          \operatorname{tr}(F_{\rho\sigma}(x)\lambda(x)).
 \end{split}
 \tag{7}
\]
The repeated indices in the second line range over all ordered
orientations, as in
[the actual current identity](../../stage30_20261124/wilson/ward/current_and_ward.md).
The physical current is \(S_\mu/g\).

Unitarity gives
\(\|U_p-U_p^{-1}\|_{\rm op}\le2\|I-U_p\|_{\rm op}\).
The squared triangle inequality for the four clover paths, with all
their complete transports, therefore gives
\[
 \|F_{\mu\nu}(x)\|_{\rm op}^2
 \le\frac14\sum_{p\in{\rm clover}_{\mu\nu}(x)}
                                      \|I-U_p\|_{\rm op}^2.
 \tag{8}
\]
Each oriented plane has four clover occurrences of each elementary
plaquette. Multiplicities remain four on a small periodic quotient.
Since \(S_W=2\sum_p\|I-U_p\|_{\rm op}^2\),
\[
 \boxed{\displaystyle
 \sum_x\sum_{\mu<\nu}\|F_{\mu\nu}(x)\|_{\rm op}^2
 \le S_W(U)/2.}
 \tag{9}
\]
No curvature is set to zero in (8) or (9).

The color Hilbert metric fixed by
\(\operatorname{tr}(T_bT_c)=-\delta_{bc}/2\) gives the trace
functional \(\lambda_a\mapsto\operatorname{tr}(F\lambda_a)\)
the exact dual norm
\[
 \sqrt{-\operatorname{tr}(F^2)/2}=\|F\|_{\rm op}.
 \tag{10}
\]
This is the two-dimensional traceless anti-Hermitian matrix identity;
no change of the integrated color or spinor space occurs.
For distinct \(\rho,\sigma\), the Euclidean Clifford matrix
\(\gamma^{\rho\sigma}\gamma_\mu\) has operator norm one.
The complete fermion row norm of every component of (7) is at most
\[
 2\sum_{\rho<\sigma}\|F_{\rho\sigma}(x)\|_{\rm op}.
 \tag{11}
\]

Assign a positive radius \(\rho_{x,\mu,a}\) to every odd current
source \(\zeta_{x,\mu,a}\). The complete exterior decomposition norm
at fermion radius \(h\), before any gauge or fermion integral, satisfies
\[
 \begin{split}
 \left\|\sum_{x,\mu,a}\zeta_{x,\mu,a}
                      \frac{(S_\mu(x))_a}{g}\right\|_{h,\rho}
 &\le\frac{2h}{g}
     \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)
                        \sum_{\alpha}\|F_\alpha(x)\|_{\rm op}\\
 &\le\frac{2\sqrt3\,h}{\sqrt{c_{\rm gauge}}}
       \left[\sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2
       \right]^{1/2}
       \left(\frac{S_j(U)}{g^2}\right)^{1/2}.
 \end{split}
 \tag{12}
\]
Here \(\alpha\) enumerates the six already retained planes
\(01,02,03,12,13,23\). The second line is Cauchy--Schwarz over the
six planes and sites, followed by (9) and (1).

For nonnegative \(u,v\), \(uv\le u^2/4+v^2\).
Apply this to the two factors in the last line of (12).
Submultiplicativity of the complete exterior norm and the full
exponential series yield
\[
 \boxed{\displaystyle
 \sup_U e^{-S_j(U)/(4g^2)}
 \left\|\exp\!\left[
       \sum_{x,\mu,a}\zeta_{x,\mu,a}
                         \frac{(S_\mu(x))_a}{g}\right]\right\|_{h,\rho}
 \le
 \exp\!\left[
 \frac{12h^2}{c_{\rm gauge}}
       \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right].}
 \tag{13}
\]
Every degree, coincident insertion and terminal saturation is in this
one bound. A full elementary source exponential may be multiplied into
(13) at the cost of its actual complete norm. Any exact source contact
factor also remains and contributes its complete coefficient norm.

The complementary Pfaffian inequality (2) of
[the complete source interface](../sources/complete_terminal_source_interface.md)
uses every physical minor and gives \(M^n\|P(U)\|_{h,\rho}\)
without a physical inverse. Equations (4), (6), and (13) now prove
for this complete terminal current generating polynomial
\[
 \boxed{\displaystyle
 \left\|\frac{Z_{\rm ref}(\zeta)}{Z_{\rm ref}(0)}\right\|_\rho
 \le A_{\rm terminal}s^{-d}
 \exp\!\left[
 \frac{12h^2}{c_{\rm gauge}}
       \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right].}
 \tag{14}
\]
The empty coefficient is exactly one. The signed fermion measure has
not been replaced by a positive measure: its sign and all its zeros
are retained in the denominator (6), and its numerator is estimated
by the unnormalized complete minors.

## 3. All twenty-one curvature-pair channels can also be retained

Include commuting marks for
\(\operatorname{tr}(F_\alpha(x)F_\beta(x))/g^2\),
for all six diagonal and fifteen off-diagonal pairs
\(\alpha\le\beta\). Give them positive radii
\(\rho_{x,\alpha\beta}\). The exact trace bound
\[
 |\operatorname{tr}(F_\alpha F_\beta)|
 \le2\|F_\alpha\|_{\rm op}\|F_\beta\|_{\rm op}
 \le\|F_\alpha\|_{\rm op}^2+\|F_\beta\|_{\rm op}^2
 \tag{15}
\]
shows that their complete exponential has norm at most
\(\exp[S_j/(8g^2)]\), provided
\[
 \max_{x,\alpha}
 \left(2\rho_{x,\alpha\alpha}
       +\sum_{\beta<\alpha}\rho_{x,\beta\alpha}
       +\sum_{\beta>\alpha}\rho_{x,\alpha\beta}\right)
 \le c_{\rm gauge}/4.
 \tag{16}
\]
Indeed the weighted sum in (15) is bounded by the left side of
(16) times \(\sum_{x,\alpha}\|F_\alpha(x)\|_{\rm op}^2\),
and (9) pays the remaining factor \(1/2\).

Use \(uv\le u^2/8+2v^2\) in (12). The complete joint current
and curvature-pair source exponential then obeys
\[
 \boxed{\displaystyle
 \sup_U e^{-S_j(U)/(4g^2)}
       \|P(U,\lambda;\zeta,\eta)\|_{h,\rho}
 \le
 \exp\!\left[
 \frac{24h^2}{c_{\rm gauge}}
       \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right].}
 \tag{17}
\]
Here \(P\) is exactly that joint exponential; \(\eta\) denotes its
commuting curvature-pair marks. Ordinary elementary sources and known
contact factors may again be retained with their complete norm costs.
All topological and orientation-odd linear combinations of these
twenty-one coefficients remain available. This is a bound on the
entire absolute Taylor series, with no removal of a degree or channel.

## 4. An interacting test that retains an energy-sized compensation

Let \(R_j(U,\lambda)\) be the entire exact source-free terminal
density relative to the reference of (1), with all scalar and higher
fermion coefficients. No logarithm or inverse Pfaffian is required.
Suppose its complete deviation satisfies the explicitly weighted test
\[
 \sup_U e^{-S_j(U)/(4g^2)}
                 \|R_j(U,\lambda)-1\|_h\le\delta.
 \tag{18}
\]
Coefficientwise integration, the full minor bound, (4), and (6) give
\[
 \left|\frac{Z_{\rm phys}}{Z_{\rm ref}}-1\right|
 \le A_{\rm terminal}s^{-d}\delta.
 \tag{19}
\]
Thus
\[
 \boxed{\displaystyle
 \delta\le\frac{s^d}{2A_{\rm terminal}}
 \quad\Longrightarrow\quad
 Z_{\rm phys}\ge Z_{\rm ref}/2>0}
 \tag{20}
\]
for real physical input. The same estimate provides a zero-free
complex perturbation domain when (18) is uniform on that domain.

For any full source polynomial with
\[
 \sup_U e^{-S_j(U)/(4g^2)}
                    \|P_j(U,\lambda;\eta)\|_{h,\rho}
 \le B_{\rm source},
 \tag{21}
\]
the exact product \(R_jP_j\) has coefficient norm at most
\((1+\delta)B_{\rm source}\exp[S_j/(2g^2)]\).
Consequently its complete normalized generating functional obeys
\[
 \boxed{\displaystyle
 \left\|\frac{Z_{\rm phys}(\eta)}{Z_{\rm phys}(0)}\right\|_\rho
 \le2A_{\rm terminal}s^{-d}
                         (1+\delta)B_{\rm source}.}
 \tag{22}
\]
This applies in particular to (13) and (17), when the exact interacting
output meets (18). The product representation must be the actual source
dictionary; its presence is not inferred from a bound on one retained
linear row.

There is a useful direct test for \(R_j=e^{V_j}\). Suppose, on every
compact field, the norm of the complete source-free interaction obeys
\[
 \|V_j(U,\lambda)\|_h\le v+\epsilon\,S_j(U)/g^2,
 \qquad v\ge0,\quad0\le\epsilon<1/4.
 \tag{23}
\]
For \(x\ge0\),
\[
 \begin{split}
 e^{-x/4}(e^{v+\epsilon x}-1)
 &\le(e^v-1)+e^v\epsilon\,x\,e^{-(1/4-\epsilon)x}\\
 &\le(e^v-1)
                  +\frac{e^v\epsilon}{e(1/4-\epsilon)} .
 \end{split}
 \tag{24}
\]
The first line uses \(e^{\epsilon x}-1\le\epsilon x e^{\epsilon x}\);
the second maximizes the displayed function at
\(x=(1/4-\epsilon)^{-1}\).
Therefore (20) is satisfied if the right side of (24) is at most
\(s^d/(2A_{\rm terminal})\). This retains the entire compensation
of order \(S_j/g^2\); it requires its complete relative-energy
coefficient to be small. A fixed absolute cap divided by \(g^2\)
does not imply (23).

## 5. Relation to the unchanged complete density norm

Equations (18) and (21) are sufficient analytic tests, not a change
to the frozen C10 or C14 definitions. At any required exterior
radius \(H\), assume their actual analogues with constants
\(\delta_H,B_{{\rm source},H}\). Keep the same \(S_j\) and the same
complete quadratic reference. The exact sourceful density relative
to \(\pi_j(U)dU\,d\gamma_0(\lambda)\) contains
\[
 \frac{2^n}{\pi_j(U)}
 e^{-S_j/g^2}
 e^{-\lambda^TC(D_j^{\rm cov}+mI-2I)\lambda/2}
 R_jP_j .
 \tag{25}
\]
Its scalar factor satisfies
\(e^{-S_j/g^2}\|R_jP_j\|_{H,\rho}
 \le(1+\delta_H)B_{{\rm source},H}\).
The original exterior bound on the complete quadratic exponential
is \(\exp[nH^2(M+2)]\); the actual normalized terminal kernel gives
\(\pi_j\ge e^{-32V/g_{\rm last}^2}\).
Under (20), the unchanged C10 density therefore has
\[
 \boxed{\displaystyle
 \left\|\frac{\rho_j}{Z_{\rm phys}}\right\|_{H,\rho}
 \le
 \frac{2^{n+1}(1+\delta_H)B_{{\rm source},H}}
      {zZ_{\rm gauge}}
 \exp\!\left[nH^2(M+2)+\frac{32V}{g_{\rm last}^2}\right].}
 \tag{26}
\]
The previously proved global or near-flat lower estimate for
\(Z_{\rm gauge}\) makes (26) explicit at the fixed terminal geometry
and positive terminal widths. The norm and coefficient content on
its left are unchanged.

## 6. What the calculation establishes

The reference result (14), and its joint twenty-one-channel
extension (17), are proved for the existing positive all-depth
terminal reference. They show that a pointwise stationary
coefficient growing as \(g^{-1/4}\) does not itself refute
integrability of the physical current divided by \(g\).
The full compact average and its signed denominator matter.

The new interacting test (18)--(24) permits a complete
energy-sized remainder; the actual generated remainder has not
been proved to pass it. The source bounds concern the terminal
fields in (7). To apply them to the original fine-lattice current,
one must first compute its complete transported polynomial,
including every generated interaction and contact, and verify
(21) at its physical source radii. The terminal mass domain,
actual scalar-reference comparison and positive terminal widths
also remain genuine input requirements.

Constants depend on the fixed terminal volume. No thermodynamic
bound, Ward mass trajectory, C14 completion or C15 iteration
follows solely from this reference calculation.
