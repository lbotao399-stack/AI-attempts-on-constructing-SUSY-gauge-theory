# External pressure after deleting the obligatory null pair

OpenAI Codex, 2027-01-01. D11. Compare
[the seam comparison](../../research/overlap_d11_nonexact_center_flux_20261226/pressure.md).
Use [background](background.md) with side $n=d/a$ in sites,
$V=n^4$, $A=n^3$. On the selected equal sides $d=3^i$ at
fixed $d$, $\beta/\log n\to b=27/(4\pi^2)$ by trajectory,
screening and tangent §5 with the gauge endpoints of orders.
This uses the bare $\beta=\beta_N-6\kappa$, retaining the
collar shift. We only need this ratio in a fixed positive
compact interval. Put $\alpha=\beta/3$, $\ell=1+\log\alpha$,
$E_*=\ell^C\alpha^{-199/100}$ allowing an increase of $C$.
Write $G_B=\int d\mu_B$ and
$P_B=p_0^\natural d\mu_B/Z^\natural_{B,0}$, $g_B=d\mu_B/G_B$.
Uniformly on all 729 labels,
\[
 \left|\log(Z^\natural_{B,0}/Z_{0,0})\right|
 +|\log(G_B/G_0)|+
 \log\int(dP_B/dg_B)^2 dg_B\ \le C V E_* .                         \tag{1}
\]
In particular multiplying the pressure difference per site by
$\beta$ still gives zero in the limit. The total log error may
diverge.

## 1. Upper comparison without a small-eigenvalue assumption

Use $s$ of pressure §1 and $F_s$ of floor §3. Write
$u=1/(8r_*)$, $r_*$ the ternary length of perimeter §4,
$C(u)$ the floor of floor §1 at zero. For any admitted field
\[
             p_0^\natural\le e^{F_s}(e^{3/4}/s)^h.
\]
For unskipped singular values $x$, the scalar summand
$\frac14(\log(x^2+s^2)-v-v^2/2)$, $v=s^2/(x^2+s^2)$,
dominates $\frac12\log x$ by the log series. Apply the
remaining summands at $x=0$. This even scalar as a function
of the real eigenvalue of $\Gamma D$ has Lipschitz constant
$C/s$.

For $j=0,1,2$ we have
\[
 \int e^{jF_s}d\mu_B
 \le e^{C A(1+\beta+s^{-1})}\int e^{jF_s}d\mu_0.                  \tag{2}
\]
Work in the double-wrap representative, dividing every face
by its maximum $e^\beta w(1)$. Cut each circle into two equal
tiles. For a single open tile reflect it successively in its
four walls onto the full torus of side $n$ with joining links
one, the four AP signs on the outside cuts. The reflected
crossings have trivial plaquettes. All internal faces have
the original bound by reversal. Compress its Hermitian
$\Gamma D$ to the single tile. Compare the full operator
to the direct sum of these 16 compressions. At a site at
distance $l$ from a wall all stencil terms of range less
than $l$ agree by locality of the paths. The sign polynomial
of finite §2 gives row two-norm error $Ce^{-cl}$ including
off-block entries and bounded error at the walls. Summing
the rank-one rows costs $CA$ in trace norm. Ordered eigenvalue
comparison thus costs $CA/s$ in $F_s$. Reflecting a whole
tile data set conjugates the operator up to sign by the
coordinate reflection, the spin matrix $\Gamma\gamma_\nu$
and site signs to restore cuts. The scalar is even. Thus all
open integrals with their compressed scalar are the same.

Drop crossing factors and integrate the free crossing links
for the upper bound by the sixteenth power of that open
integral times $e^{CA/s}$. For the untwisted lower bound
restrict boundary tangential links of one tile to a heaviest
joint bin in a fixed sufficiently fine chord partition.
There are at most $e^{CA}$ bins. Use independent copies
with alternating reflections, integrating joining links in
a small fixed ball about one. Opposite tangential links match
to within one bin, and faces crossing two cuts have only
joining links. Thus all these faces are in a fixed positive
neighbourhood with log cost $C(1+\beta)$, including the
joining Haar costs. The comparison in reverse proves (2).
It applies to the full coefficient, with 32 rows per site.

By heat (1) at parameters one and two and pressure (1) at
zero, the right-hand integrals before their prefactor are
at most $G_0(Z_{0,0}/G_0)^j e^{C V E_*}$.
The cut cost and $O(\ell)$ from the skipped terms are
$o(VE_*)$. Thus we have all the upper moments needed in (1).

## 2. Lower comparison in the frame of the original vacuum

On $\mathcal G_{2K}$ of perimeter use the periodic frame
$U_e=g_x e^{X_e}g_y^{-1}$ there, $\max|X_e|\le C\sqrt{\ell/\alpha}$.
Take $Q$ from background §3. For all outgoing wraps sample
independent flat Lie variables $Y_e$ uniformly on the ball of
radius $\alpha^{-1/2}$. Denote the product law by $\rho$.
In this frame set
\[
 R_e(t)=Q_e \exp(t Z_e),\quad
 Z_e=\begin{cases} Y_e&\text{wrap},\\
            \log(Q_e^{-1} e^{X_e})&\text{otherwise},
       \end{cases}
 \quad U'_e(t)=g_x R_e(t)g_y^{-1}.
\]
Here $\|Z\|_\infty\le C\sqrt{\ell/\alpha}$. For
$t\in I=[1-\alpha^{-6},1]$ and every nonnegative $H$,
\[
 \int_{\mathcal G_{2K}}d\mu_0\int H(U'(t))d\rho
 \le e^{C(V\alpha^{-5}+(1+\alpha)A)}\int H\,d\mu_B .              \tag{3}
\]
First replace nonwraps only. The displacement has sup norm
$C\alpha^{-6}$ and maximum-norm Lipschitz constant
$C r_*\alpha^{-6}$ by differentiating in $t$ before using
the frame bound of perimeter (5). Hence the map is injective
on the event and has inverse log Jacobian cost $CVr_*\alpha^{-6}$
by the trace series in real dimension $32V$. Use local smooth
charts as in floor §2. The original faces stay near identity
and the gauge log changes by at most $CV(1+\alpha)\alpha^{-6}$.
On the image recover the input frames and redraw the wraps.
Their Haar density is at most $(C\alpha^4)^{4A}$ by the
eight-dimensional exponential Jacobian. Only $O(A)$ faces
meet a wrap. All new corrected faces are within
$C\sqrt{\ell/\alpha}+C/n^2$ of one and their log ratio cost
is at most $C(1+\alpha)$ each on the redraw. Enlarge the
image, integrating out the old wraps. This proves (3).
Using $H=1$ and perimeter (4) proves the lower pure bound.
For the two actual endpoint overlaps the changed hops have
trace norm at most $C(A+V\alpha^{-6})$. Apply the fixed
gap sign contour of finite §2 and the floor Lipschitz bound:
\[
 |\log C(u;U'(t))-\log C(u;U)|\le C(A+V\alpha^{-6})/u.            \tag{4}
\]

## 3. The fixed minor

For these fixed input data continue $K(t)=\Gamma D(R(t))$
on $|t|\le4$ by inverse reverse hops and complex conjugation
action in the sense $Y\mapsto RYR^{-1}$. By the sign contour
at the gapped reference and its resolvent series
$\|K(t)-K(0)\|\le D_*=C_0\sqrt{\ell/\alpha}$.
Use the spectral subspace of $|K(0)|$ through $4D_*$.
By background (2) it has rank $k\le2h+C V D_*^4$.
The high block has inverse norm at most $1/(3D_*)$ and the
Schur complement $S$ has norm at most $6D_*$. Both triangular
inverses in the factorization cost at most $4/3$.
Take the principal compression $S_+$ removing the **reference**
null vectors. For $f(t)=\det(S_+/(6D_*))$,
\[
 |f|\le1,\qquad -\log|f(0)|\le
         \int_0^{6D_*}CVv^4\,dv/v\le C V D_*^4
\]
by (2) of background. At real $t$ on $I$ at least $2h$
singular values vanish by the flux constraint. Where $f\ne0$
there are exactly that many. The product of the remaining
singular values of $S/(6D_*)$ dominates $|f|$ by the exterior
power norm. Each ordered singular value of $K$ dominates
$9/16$ times the corresponding one of $S\oplus K_{22}$.
After skipping $2h$, no high value costs anything at the
floor $u$ and a low one $v$ costs at most
$\frac12\log(6D_*/v)$. Thus
\[
 p_0^\natural(U'(t))\ge C(u;U'(t))\,u^{-h}|f(t)|^{1/2}.
\]
At zeros the lower bound holds trivially. Jensen, removal
of zeros through a radius between two and three, and Harnack
on the remaining positive negative logarithm as in floor §2
bound the average of $-\log|f|$ on $I$ by $CV D_*^4\ell$.
In particular at least half the interval pays at most twice
that bound, uniformly in $U,Y$.

Take $H=p_0^\natural$ in (3) and average on $I$. By (4)
and $D_*^4\ell=o(E_*)$ the result is at least the following
lower bound for $Z^\natural_{B,0}$:
\[
 \tfrac12 e^{-CVE_*}\int_{\mathcal G_{2K}} C(u;U)d\mu_0.
\]
On that event floor §3 gives $\log C(u)\ge F_s-
CV\ell(s^4+r_*^{-4})$. Heat (1) retains the event in the
tilted integral at log cost $\le CV E_*$. Since
$e^{F_s}\ge p_0$ this proves the lower bound. Together
with (2) at all three parameters it proves (1) by substitution,
using Jensen for the nonnegative log moment. The argument
never compares densities on two disjoint fundamental collars.
