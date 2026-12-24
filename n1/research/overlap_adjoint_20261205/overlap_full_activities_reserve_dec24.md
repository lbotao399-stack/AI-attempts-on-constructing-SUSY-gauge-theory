# A positive split that survives another ternary step

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [domain (2)](overlap_full_activities_domain_dec24.md)
at **6b33f49d0359be7db8f0dcb3bd1da207d6ff35a5**.

## 1. The permanent gauge term

Write $V$ for the outgoing **links** in this note. In the
[tree coordinates §1](overlap_neutral_decay_freeze_dec24.md),
blob **ace34ccb92601ba86584c3cf6db12153caa1fae6**, set
$R_e=1$ internally, $R_e=V(X,\mu)$ on crossings from the
cell $X$ in direction $\mu$, and $U_e=\exp(v_e)R_e$.
The tree and solved links have $v_e=0$. Use all $240$ hard
links and the $80$ independent frame Haar variables per cell.
The latter rotate the entire integrand. In particular they
must be kept in any noninvariant row. For the hard logarithms
one may use Lebesgue measure on $\mathbb R^3$ with smooth
weight
$$
        J(v)=\frac1{2\pi^2}
          \frac{\sin^2|v|}{|v|^2}\,\omega(|v|),                      \tag{1}
$$
where $\omega=1$ through $\pi/2$, zero from $3\pi/2$ on,
$\omega(t)+\omega(2\pi-t)=1$ for $\pi/2\le t\le3\pi/2$.
Use the normalized integral of a symmetric smooth positive
bump on this interval. The two radial preimages with opposite
axes have complementary weights. The sphere element
$\sin^2 t\,dt\,d\Omega$ proves that (1) gives probability
Haar, including its constant. On this support
$|v|\le4|1-\exp(v)|$.

Write $p$ for a fine face and $P$ for a coarse face in this
step. Let $I_X$ consist of the positive fine faces based in
$X$ and its four forward neighbor cells. Count the five
copies in summing over $X$. Set
$$
 M=4096(1+240(4\cdot144)^2),\qquad
                   d'=\frac{d}{10 M}.
$$
For each $X$ form
$$
 R_X=\frac d{10}\sum_{p\in I_X\ \mathrm{faces}}|1-U_p|^2
    -d'\left(
    \sum_{\substack{e\text{ based in }X\\\mathrm{hard\ links}}}|v_e|^2+
    \sum_{\substack{P\text{ based at }X\\\mathrm{faces}}}|1-V_P|^2
    \right).                                                        \tag{2}
$$
This is nonnegative. Indeed the comparison word of a hard
link uses at most $144$ interchanges, all on faces based
in its own cell and never crossing two directions. Each
coarse face uses nine elementary faces. The chord of a product
is bounded by the sum of the chords. The claimed constant
even allows every interchange to charge the same face.
Consequently the exact gauge energy in (2) of the domain,
before multiplication by $\beta$, is
$$
   d'\sum_{e\ \mathrm{hard\ links}} |v_e|^2
   +d'\sum_{P\ \mathrm{faces}} |1-V_P|^2
   +\sum_{\gamma\ \mathrm{pieces}}R_\gamma(v,V).                    \tag{3}
$$
The pieces are (2), $d|1-U_p|^2/2$ on each fine face
and every undeleted incoming $R_\alpha$. The last type only
can be deleted. Use all pieces, including candidates for
deletion, in the following reference calculation.

## 2. Independent linearized faces

Use right translation to write the fine plaquette as
a product of four exponentials of real rotations of $\pm v_e$
in order, times $R_p$. The latter is identity off doubly
crossing faces and the corresponding coarse $V_P$ on them.
Denote the linear sum of the four rotated arguments by
$(B_V v)_p$. This is the hard differential of
[balls (1)](overlap_neutral_decay_balls_dec24.md),
blob **80ddd3a24eaffc6bdcf2c69c23dbd95341055df2**.
Let $f$ be an independent list of imaginary quaternions
on coarse faces and $J_C f$ its copies on the doubly
crossing faces, zero elsewhere. In each piece take the
quadratic form $Q_\gamma(v,f)$ by the replacements
$$
       1-U_p\ \text{inside a squared chord}\ \longmapsto
           -(B_V v+J_C f)_p,\qquad
       \operatorname{Im}U_p\longmapsto(B_V v+J_C f)_p .
$$
Replace each coarse squared chord in (2) by $|f_P|^2$,
and evaluate coefficient matrices at the links $R_e$.
Keep all rotations in $B_V$ at the **actual** $V$.
These forms are nonnegative for every $V$ and independent
arguments. Only (2) needs checking. For a hard link the
interchange product differentiated at zero bounds $|v_e|$
by $144$ times the maximum norm of the linearized non-double
faces based in the same cell. In this calculation the
conjugator derivatives cancel because the reference faces
there are identity. For each $P$ at $X$ take one double
face based in $X$. Its four hard links have bases in $X$
or its forward neighbors. Thus
$$
 |f_P|\le (1+4\cdot144)
              \max_{p\in I_X}|(B_V v+J_C f)_p|,\qquad
 240\cdot144^2+6(1+4\cdot144)^2\le M .
$$
This proves the assertion even on a nonflat array. On a
piece with all its external face chords small, inserting
$f_P=\operatorname{Im}V_P$ gives
$$
  |R_\gamma(v,V)-Q_\gamma(v,f)|
       \le C_\gamma
        \big(\|v\|_{\rm local}+\|1-V_P\|_{\rm local}\big)^3 .        \tag{4}
$$
Use Euclidean product norms on the local lists. Indeed the
real part of a unit quaternion near one differs from one by
half its squared chord. The product rule gives a second-order
error for the imaginary part, and the matrix coefficients
change by at most their first derivative bound times the
hard displacement. This proof with Taylor integrals bounds
derivatives too, losing at most one small factor per
unscaled derivative up to three. Higher derivatives use
the compact $k+3$ bounds.

## 3. Finite range centering

Use the full quadratic with the external permanent term
kept separate. Let $K^0$ be the $v$ Hessian of
$$
 d'\|v\|^2+\sum_{\gamma\ \mathrm{pieces}}Q_\gamma(v,f)
     =\tfrac12\langle v,K^0v\rangle+\langle v,L f\rangle
             +\sum_{\gamma\ \mathrm{pieces}}Q_\gamma(0,f).           \tag{5}
$$
The product real sphere metric supplies the pairings.
Then $K^0\ge 2d'1$. Let $M_0\ge1+2d'$ be any upper
bound on $1+\|K^0\|$, for example one plus its maximum
absolute block row sum, enlarged to use the uniform
coefficient bounds. Put $\sigma=1-2d'/M_0$ and
$$
 \begin{aligned}
 T_J&=M_0^{-1/2}\sum_{\substack{0\le l\le J\\
                      \mathrm{binomial\ series}}}
         4^{-l}{2l\choose l}(1-K^0/M_0)^l,\\
 K_J&=T_J K^0 T_J-1,\qquad
 v^*(f)=-T_J^2 L f .
 \end{aligned}                                                       \tag{6}
$$
Here $J$ is a positive integer, separate from the Haar
density. The eigenvalues of $T_J$ lie in
$[1/\sqrt{M_0},1/\sqrt{2d'}]$. One has
$$
 \|K_J\|\le 2\sigma^{J+1}/(1-\sigma),\qquad
                K^0 v^*(f)+L f=-K_J L f.                            \tag{7}
$$
Indeed $0\le1-\sqrt{K^0}T_J\le\sigma^{J+1}/(1-\sigma)$.
The sign in (7) follows from $K^0 T_J^2=1+K_J$.

The new list of positive terms in the domain is
$$
         d'|v^*_e(f)|^2,\qquad Q_\gamma(v^*(f),f),
                       \qquad f_P=\operatorname{Im}V_P.            \tag{8}
$$
In (8) there is one term per hard link and one per piece.
These are finite range positive semidefinite forms in
independent face coordinates with smooth coefficients.
The new permanent coefficient is $d'$, on the **full chord**.
In particular it controls a central plaquette $-1$.
If the hard Hessian is inverted exactly, the minimum of
(5) is the corresponding Schur energy. Evaluating at (6)
adds exactly
$$
  \tfrac12\|(K^0)^{-1/2}K_J L f\|^2
               \le (4d')^{-1}\|K_J\|^2\|L f\|^2 .
$$
No approximation of the measure is made. The discrepancy,
the first derivative in (7) and the full nonlinearity remain
in the integral.

For later use let $l_0$ bound the ranges in (5), including
coefficient dependence. A term of power $l$ in (6) has support
in a ball of radius $(l+1)l_0$ about its row, with at most
$C(1+(l+1)l_0)^4$ sites. Its undifferentiated operator bound
before the prefactor is $\sigma^l$. For $n\le k+3$ derivatives
the product rule replaces at most $n$ factors, at cost bounded
by $(1+l)^n$ times the $n$th power of one plus the maximum
derivative norm, times $\sigma^{(l-n)_+}$. Summing derivative
positions over the ball adds at most
$[12C(1+(l+1)l_0)^4]^n$. The same count for both endpoints
gives the **unweighted** rooted estimate. The same argument applied to
the absolutely convergent binomial tails gives a polynomial
times $\sigma^J$ for (7) through the fixed derivative order, still unweighted. For the finite
polynomial $K_J$ take one ball per entry and choose
$s C(1+(2J+2)l_0)^4\le1$ in domain (1), including the support of
the coefficient dependencies. This costs at most $e$ after
the polynomial has been combined and estimated. No such bound
using one ball per power at fixed positive $s$ is asserted
for an infinite series.
For fixed incoming bounds all row and column sums in (6)
are bounded independently of $J$.
Thus after the first integration the undifferentiated
coefficient matrices in (8) have **bounded absolute row sums
after summing the pieces**, uniformly in $J$. This follows
by multiplying the absolute rows and columns in (5) and
(6), with the finite incoming incidences. Their ranges and
the number of pieces meeting a site grow at most polynomially
in $J$. In particular the second $M_0$ can be fixed
independently of the first $J$, since the linearized
plaquette map has bounded row and column sums.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
