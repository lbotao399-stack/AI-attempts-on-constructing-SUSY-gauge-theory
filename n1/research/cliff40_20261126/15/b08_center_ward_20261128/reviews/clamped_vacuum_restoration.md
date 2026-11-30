# Exact restoration on singular histories and a Wilson-sector test

Independent AI review by OpenAI Codex for Li Botao, issue 149, 30 November 2026. The [terminal restoration](../physical_period/terminal_restoration.md) uses $A=D+B$ with a positive, charge-compatible penalty $B$ of rank at most $2n$, and the actual scalar $w=\det(c_L)^{1/2}$ in the clamped vacuum. On the bare forest event $\operatorname{Re}D\ge hI$, the sandwich by $(hI+B)^{1/2}$ bounds $T=B^{1/2}A^{-1}B^{1/2}$ by $\rho=3/(Lh+3)$. The left and right factors $A^{-1}B^{1/2}$ and $B^{1/2}A^{-1}$ each cost at most $\sqrt{\rho/h}$. Counting $A^{-1}$ as the first inverse term leaves a geometric tail at most $h^{-1}\rho^q/(1-\rho)$ after $q$ terms. Along $A-tB$, $0\le t\le1$, the Pfaffian stays positive. Sylvester's identity gives its log change as half the continuous trace logarithm. From rank at most $2n$, each trace power costs at most $2n\rho^j$ even if $T$ is nonnormal. The logarithmic tail after term $q$ is at most $n\rho^{q+1}/((q+1)(1-\rho))$.

**Exceptional histories.** To retain exact contributions from the bare forest exception using only clamped raw sources, let $\lambda$ be the fine Majorana field, $C_f$ its original charge, and $Y$ a physical fine insertion, including $Y=1$. With the original oriented Berezin measure, denote its undivided clamped integral by $I_A(Y)$, including $w$ once. At every gauge history,
$$
 \frac1w\sum_{\substack{0\le j\le n\\{\rm compensating\ pair\ insertions}}}
 \frac1{j!} I_A\!\left(Y\left[\tfrac12\lambda^T C_f B\lambda\right]^j\right)
 =
 \int Y\exp\!\left[-\tfrac12\lambda^TC_f D\lambda\right]d\lambda .
$$
Indeed the skew bilinear $C_fB$ has at most $n$ skew pairs, so its $(n+1)$st Grassmann power vanishes. Adding the two quadratic exponents subtracts $B$ from $A$, and division by $w$ removes the original terminal contact scalar. Elementary two-row coefficients and the vacuum on a singular history are all included. Integration of this finite polynomial against the original normalized outgoing transitions preserves the identity. Thus exact clamped polynomials on the exceptional set can accompany truncated trace and inverse series on the good set, for errors below the bare exceptional probability. This finite identity supplies no cost bound for evaluating all its terms.

**A physical noncommuting sector.** Set all fundamental fine links to identity. Use one factor-three block on a fine torus of side $N=3P$ with $P$ odd and sufficiently large for the original patch. Select zero spatial momentum and eigenvalue $-1$ for time translation by three fine sites. Its $P$th power implements the antiperiodic sign. Choose the fine seam between centered cells. On the three temporal residues the forward covariant shift and the first penalty are
$$
 S=\begin{pmatrix}0&1&0\\0&0&1\\-1&0&0\end{pmatrix},\qquad
 B=\tfrac13\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix}.
$$
In the two temporal gamma eigenspaces $D=(1+m)I-S$ and $D=(1+m)I-S^T$. Its two spin multiplicities and three adjoint colours give six copies of each temporal block. Since $S^3=-I$, the determinant of each $D$ is $(1+m)^3+1$, and
$$
 \det(D+B)=\frac{3m^3+12m^2+16m+9}{3}.
$$
For example this follows by adding $\mathbf1^T\operatorname{adj}(D)\mathbf1/3$ to $\det D$, using $\operatorname{adj}(D)=(1+m)^2I+(1+m)S+S^2$ and $\mathbf1=(1,1,1)^T$. The ratio for the real Pfaffian in this sector at $m>0$ is
$$
 \frac{\operatorname{Pf}(C_fD)}{\operatorname{Pf}(C_fA)}
 =
 \left[\frac{3(m+2)(m^2+m+1)}{3m^3+12m^2+16m+9}\right]^6 .
$$
At $m=1/2592$ the bracket is $34848680545/52278618241$. The factor inside the sixth power is $1-\operatorname{tr}(B^{1/2}A^{-1}B^{1/2})$ for one three-residue block, by its rank one determinant lemma. It verifies the half-trace, sign and six charge pairs in this sector. Other momentum sectors supply their own factors to the full vacuum. At all positive-endpoint fields one may use $h=m$ from the Wilson half-gradient. A negative endpoint uses its forest event and the exact exceptional polynomial or its established signed error estimate.
