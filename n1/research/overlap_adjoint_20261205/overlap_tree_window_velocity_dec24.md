# A positive fraction of the descending row spectrum in a shrinking interval

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the target](overlap_tree_window_target_dec24.md) and
[the cell reduction (1)–(4)](overlap_tree_window_cells_dec24.md)
at **b5e4612b29cdfad71f26d6ed7e46417db76011ce**.

For every prescribed descending cell of ternary side
$\beta^2\le b\le N/32$ and every $0\le m\le1$ we obtain
$$
 \boxed{\displaystyle
 \frac1{12}\mathbb E_m\operatorname{Tr}\left[
 Q_b^{\rm cell}
 \mathbf1_{\{\beta^{-11/10}<|D|\le\beta^{-3/5}\}}
 (Q_b^{\rm cell})^\dagger\right]
              \ge \sqrt2-1-C\beta^{-1/512}.}                       \tag{1}
$$
The trace averages the twelve output directions of the given
mean. The expectation uses the unmodified thermal vacuum.
In particular this concerns a pair of actual descending paths
and includes arbitrarily small positive masses and zero.
The proof first bounds the portion **below** the window,
including every exact zero mode.

## 1. A commutator on the smaller cell

Use $A=\Gamma D$, $S=\operatorname{sign}H=2A-\Gamma$,
$B_t=t^2/(A^2+t^2)$ and the width $w$ of the cell reduction.
Fix an axis $\mu$. Choose a real periodic multiplier $f$
of that coordinate with successive differences bounded by one,
equal to the lifted coordinate relative to the lower corner on
the cell and one extra site at both ends. Return linearly along
the remaining arc. This is possible since $w+2<N/2$, and
$\|f\|\le 2w$. Define the Hermitian matrix $K=\mathrm i[S,f]$.

Let $u$ be a unit column in the range of
$(Q_w^{\rm cell})^\dagger$. For any constant spin matrix $M$
the shifts commute with $M$. Thus with
$\delta(u)=\sum_{\nu\ \mathrm{axes}}\|(1-T_\nu)u\|$ we have
$\delta(Mu)\le\|M\|\delta(u)$.
The Wilson stencil of the target gives
$$
 \|[H,f]\|\le1,\qquad
 \|(H+\Gamma)u\|\le C\delta(u),\qquad
 \|[H,f]u-\Gamma\gamma_\mu u\|\le C\delta(u).                       \tag{2}
$$
Indeed the two hops in direction $\mu$ have orthogonal
complementary spin projections before multiplication by
$\Gamma$. Their scalar differences of $f$ have modulus at
most one. For the last bound, on a column supported in the
cell the commutator of the Laplacian increment with $f$ is
$-(T_\mu-T_\mu^\dagger)/2$ and that of the difference is
$(T_\mu+T_\mu^\dagger)/2$. The spin signs are in both shifts.
The last two bounds in (2) apply to every $Mu$ with an extra
factor $\|M\|$ on the right.

For $R_r=(H-\mathrm i r)^{-1}$ and
$R_r^0=(-\Gamma-\mathrm i r)^{-1}$,
$$
 K=-\frac{\mathrm i}{\pi}\int_{\mathbb R}R_r[H,f]R_r\,dr,\qquad
 \|K\|\le\frac1\pi\int_{\mathbb R}\frac{dr}{1/2+r^2}=\sqrt2 .
$$
The first formula follows by symmetric integration of each
scalar resolvent to obtain the sign, then the inverse
commutator identity. The commutator integral converges
absolutely. By (2) and $R_r-R_r^0=-R_r(H+\Gamma)R_r^0$,
$$
  \|(R_r-R_r^0)Mu\|\le C\|M\|\delta(u)/(1+r^2).
$$
First replace the right resolvent on $u$, then replace the
middle commutator on $R_r^0u$ using (2), finally the left
resolvent on $\Gamma\gamma_\mu R_r^0u$. The total integrand
error has norm at most $C\delta(u)/(1+r^2)$. Since
$\Gamma\gamma_\mu$ anticommutes with $-\Gamma$,
$$
 R_r^0\Gamma\gamma_\mu R_r^0
                  =-\frac{\Gamma\gamma_\mu}{1+r^2},\qquad
 \boxed{\displaystyle
   \|Ku-\mathrm i\Gamma\gamma_\mu u\|\le C\delta(u),\qquad
   \|B_t K B_t\|\le4tw .}                                          \tag{3}
$$
The last bound uses $K=2\mathrm i[A,f]$ and
$\|AB_t\|\le t/2$. It does not require regularity of
$B_t u$ or small curvature throughout this cell.

## 2. The twelve input columns

Take an orthonormal spin eigenbasis of the Hermitian involution
$\mathrm i\Gamma\gamma_\mu$, and an orthonormal color basis.
For the twelve unit columns $u$ obtained from these products
by $(Q_w^{\rm cell})^\dagger$, the eigenvalue of
$\mathrm i\Gamma\gamma_\mu$ is still $+1$ or $-1$ because
the spin transports are signs. For each such column,
$$
                           \mathbb E_m\delta(u)\le C\beta^{-1/16}.    \tag{4}
$$
To see this, take the largest ternary side $d\le\beta^{1/8}$.
A fraction $1/d$ of sites in the cell cross a width-$d$
boundary in any given forward shift. Including its outside
incoming sites, the squared error they contribute is at
most $C/d$ by the site norm $w^{-2}$. On each other edge
the two transports share their entire prefix down to that
small cell. The two remaining paths and the joining edge
bound a word that can be contracted by at most $C d^2$
elementary faces. Indeed sort the two monotone paths to the
same endpoint into increasing coordinate order by adjacent
unit swaps. Their spin transition is the same on the lift.
Each swap costs at most the adjoint chord of its plaquette.
Each squared chord has expectation at most $C/\beta$ by
[translated tails (2)–(3)](overlap_path_law_dec20.md) at
length one and threshold zero, using translation invariance
and the bounded chord on the exception. No independence of
faces is used. By the triangle inequality in second mean
the expected squared error summed over these sites is at
most $C d^4/\beta$. Taking square roots proves (4).

Put $p=\langle u,B_t u\rangle$ and $y=B_t u-pu$.
Then $0\le p\le1$, $\langle u,y\rangle=0$ and
$\|y\|^2\le p(1-p)$ by $B_t^2\le B_t$. Apply (3) with
the sign of the spin eigenvalue. The mixed terms cost
at most $2Cp\delta(u)\|y\|$ by orthogonality. Hence
$$
  4tw\ge p^2-C\delta(u)-\sqrt2\,p(1-p).
$$
For $p\ge\sqrt2/(1+\sqrt2)$ divide by $p$ using this
lower bound. For smaller $p$ the following inequality
already holds:
$$
                    p\le 2-\sqrt2+C(\delta(u)+tw).
$$
Average over the twelve columns and the original gauge law.
By (4), $tw\le C\beta^{-1/512}$ and cell reduction (4),
$$
                 X_b(t)\le 2-\sqrt2+C\beta^{-1/512}.                \tag{5}
$$
This argument uses the compression of the **same**
$B_t$ on both sides of the commutator.

## 3. Sharp thresholds and the remaining problem

On $[0,\beta^{-11/10}]$ the reciprocal of
$t^2/(x^2+t^2)$ is bounded above by
$1+\beta^{-11/5}L^2\beta^{2/256}\le1+C\beta^{-1/512}$.
Consequently (5) also bounds the normalized mean trace of
the sharp projection through $\beta^{-11/10}$, with the
constant enlarged. For the upper tail apply
[row spectrum (1)](overlap_row_spectrum_dec21.md) at
$\beta^{-3/5}$, using the translated estimate.
For clarity, in its notation the maximum width is $N/32$
and our $b$ is its variable ternary width. The expectation
of the translated mean equals that of the specified cell
by translation invariance of $\mathbb P_m$ and restoration
of the seam. Its normalized trace above $\beta^{-3/5}$
is therefore at most
$$
 C\beta^{3/5}\big(b^{-1}+\ell^{53/4}\beta^{-5/8}\big)
                         \le C'\beta^{-1/512}.
$$
The total normalized trace is one. Subtraction proves (1).

For the physical choice $a=(32b)^{-1}$, $m>0$, the ordinary
covariance $aD_m^{-1}$ on the entire spectrum **above**
$\beta^{-11/10}$ has norm at most $a\beta^{11/10}$, since
$|D_m|^2=m^2+(1-m^2)|D|^2\ge |D|^2$.
For a fixed physical width with $b$ growing exponentially
in $\beta$ this vanishes. The portion below this cutoff
still permits weight $2-\sqrt2+C\beta^{-1/512}$ and costs
up to $a/m$ per unit weight. The estimate does not prove
the required vanishing ordinary surplus, a mass gap, or
an excited state in the limiting reflected form.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
