# Filling all unobserved plus slots on a weak field of arbitrary index

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap [D05](../../milestones/catalog.md#d05).
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Same packet, map and main as [the spectrum target](overlap_spectrum_target_dec25.md).
Input **43e7d4406f04185b770d1718054d0dc3fdb7fd72**.
The missing estimate here is a **relative** lower bound on a
fixed-charge part of the integrated density after keeping only
well separated sites. We use a triangular compression also
suggested in the independent preflight by OpenAI Codex GPT-6
/root/folded_review.

## 1. The two diagonal compressions

Fix a stride $K\ge3$ equal to a power of three. On a thermal
torus of side $n$ divisible by $K$ let the observed sites
be the multiples of $K$ in all four coordinates, with a
common translation allowed. Denote by $R$ the space of all
slots at these sites, by $O$ the plus space at the other
sites and by $E$ the minus space at the other sites.
Use orthogonal projections $P_R,P_O,P_E$ in the site metric.
Write $H=P_M(U)$ for the smooth-column reference of
[bands (1)–(6)](overlap_occupied_bands_dec24.md),
blob **f7332454fb005e30cec2a97a8cb97eaced2631b5**, $M>1$.
Let $\eta$ be the maximum fundamental plaquette chord.

For $\eta$ small enough depending on $K$ there is $c_K>0$
independent of $M,n,U$ such that
$$
  \|H o\|^2\ge 2c_K\|o\|^2\quad(o\in O),\qquad
  \|(1-H)e\|^2\ge 2c_K\|e\|^2\quad(e\in E).                        \tag{1}
$$
To see this use the common free diagonal symbol on the
respective chiralities,
$$
 d_M(p)=\frac{1}{1+v_M(p)\cdot v_M(p)},\qquad
 l(p)=\sum_{\substack{1\le\mu\le4\\\mathrm{lattice\ axes}}}
                                      (2-2\cos p_\mu).
$$
By bands §2, $|v_M(p)|\le C/|p|$ on the punctured real cube,
and all derivatives of $d_M$ of each fixed order are uniformly
bounded across zero. Hence $d_M\ge c l$ for a fixed $c>0$,
also at zero by continuity. Write $T_U$ for transport of a
Fourier series as in bands §3, with adjoint matrices, average
of coordinate orders, and thermal signs on the cover. Then
$T_U(l)$ is the covariant nearest-neighbor Laplacian.
For a vector $f$ vanishing on the observed sites,
$$
 \|f\|^2\le 4K^5\langle f,T_U(l) f\rangle .                         \tag{2}
$$
Partition into translates of the cell with offsets $0$ through
$K-1$ on each axis. In each cell telescope the transported
differences from its marked corner to each site along an
increasing coordinate path. Each path has at most $4K$
steps and each cell has $K^4$ endpoints. Cauchy–Schwarz,
unitarity including the seam and summation give (2).

For $\delta=c/(16K^5)$ use the positive real square root
$q_M=(d_M-c l+\delta)^{1/2}$. Its derivatives through order
eight are bounded in terms of $K$, by the lower bound
$\delta$ on the argument. Its Fourier coefficients have
uniformly summable absolute second moments by integration
by parts along a largest displacement coordinate.
Order reversal gives $T_U(q_M)^*=T_U(q_M)$. By the
path sorting estimate of bands §3,
$$
 \|T_U(q_M)^*T_U(q_M)-T_U(d_M)+cT_U(l)-\delta\,1\|
                  \le C_K\eta .
$$
Indeed every interchange costs at most $2\eta$, even
when the two paths have a common nonzero winding.
The square of the transported free involution differs
from one by at most $C\eta$. Replacing it by its sign
therefore changes its norm by at most $C'\eta$ in
difference. This gives $T_U(d_M)$ up to that error for
both chiral compressions in (1). Their lower bound is
$c/(4K^5)-\delta-C'_K\eta$, proving (1). No global
small-potential gauge has been used.

## 2. A test bra with a bounded inverse on the occupied plane

Use $V=n^4$. In [stationary §1](overlap_occupied_stationary_dec24.md),
blob **be6db9289afcec35ad04616a858153b785a437dd**,
the displacement is $C_s=(1-H)G_sH$. Let $W$ be the
plane $(1+C_s)\operatorname{ran}H$ and $P_W$ its
orthogonal projection. As $n$ increases and $\eta$
decreases, $\|C_s\|$ tends to zero uniformly in the
history length on unrepaired fields. Indeed for any
fixed length cutoff the nonwinding curvature rows
are bounded by a constant times $\eta$, and the
absolute tail tends to zero uniformly by
[repair §2](overlap_occupied_repair_dec24.md),
blob **675aca93ccc4f06c717cfcd21657901feff34368**.
The isometry from $\operatorname{ran}H$ obtained by
multiplying $1+C_s$ on the right by
$(1+C_s^*C_s)^{-1/2}$ there differs from inclusion by
at most $2\|C_s\|$ for $\|C_s\|\le1$.
Consequently (1) holds with $P_W$ and $c_K$ in
place of $H$ and $2c_K$ after increasing the minimum
side and decreasing the chord bound. Take $c_K\le1$.

Put $W_0=W\cap O^\perp$, $W_1=W\ominus W_0$ and
$F=O\oplus P_R W_0$. The map $P_O:W_1\to O$ is onto,
with inverse norm at most $c_K^{-1/2}$ by its adjoint
on $O$. Also $\|P_E|_W\|=\|P_W|_E\|\le\sqrt{1-c_K}$.
For $w\in W_0$ it follows that $\|P_Rw\|\ge\sqrt{c_K}\|w\|$.
In the indicated order of summands the matrix is
$$
  P_F|_{W_1\oplus W_0}
       =\begin{pmatrix}P_O|_{W_1}&0\\
         P_{P_R W_0}|_{W_1}&P_R|_{W_0}\end{pmatrix},
 \qquad \|(P_F|_W)^{-1}\|\le 2c_K^{-1/2}+c_K^{-1}\le 3/c_K .       \tag{3}
$$
Here $P_F$ and $P_{P_R W_0}$ are the orthogonal
projections onto the displayed spaces. The last
estimate follows by solving the first row and then
the second. In particular $F,W$ have the same dimension.

Use a normalized filled wedge $\Psi_F$ of $F$, with
phase chosen so its pairing with the displaced
reference wedge is positive. With $r=\operatorname{rank}H$
the determinant of (3) gives
$$
 A=\langle\Psi_F,\bigwedge(1+C_s)\Psi_H\rangle
  =|\det(P_F|_W)|\,
      \det\nolimits_{\operatorname{ran}H}(1+C_s^*C_s)^{1/2}
  \ge(c_K/3)^r .                                                     \tag{4}
$$
The first determinant uses orthonormal frames.
All slots in $O$ are filled in $\Psi_F$, and every
slot in $E$ is empty. Under [words (1),(5)](overlap_occupied_words_dec24.md),
blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**,
this bra sees only words on $R$ of plus count minus
minus count $6V-r$. This remains true if its orientation
is chosen separately at each $U$.

## 3. Relative control of the correction

Let $D=(P_F|_W)^{-1}P_F(1-P_W)$, viewed as a map into
$W$, and $T=1-D$. Then $D^2=0$, $T^{-1}=1+D$,
$T|_W=1$, $T(W^\perp)\subset F^\perp$, and
$\|T^{\pm1}\|\le1+3/c_K$. Thus for the unit filled
wedge $\Psi_W$ with the orientation of the displaced ket,
$$
 \langle\Psi_F|\bigwedge T
      =\langle\Psi_F,\Psi_W\rangle\langle\Psi_W|,\qquad
           (\bigwedge T)\Psi_W=\Psi_W .
$$
Both sides of the bra identity vanish off degree $r$.
On that degree any wedge containing a vector in
$W^\perp$ has zero evaluation after applying $\bigwedge T$.
Conjugating an operator by $(\bigwedge T)^{-1}$ on
the left and $\bigwedge T$ on the right sends a
creation column $f$ to $T^{-1}f$ and a removal column
$f$ to $T^*f$. Each projected site letter in $E_H$
therefore costs at most $1+3/c_K$ in operator norm.

Choose the letter weight $h\ge1+3/c_K$ in
[components §1](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**,
before increasing $x$. On a wholly good configuration
at level $s<N$ the exceptional packing is one. For the
regular log $R_s$ of [reset (1)](overlap_occupied_reset_dec24.md),
blob **24c9d1a2838b102f244d857bf10b0a29ab61f043**,
the sum of the absolute weighted coefficients is at
most $V w(x_s)/1000$. Expanding the exponential with
its constant term removed gives
$$
 \boxed{\displaystyle
 \left|\frac{\langle\Psi_F,E_H(e^{R_s})
                  \bigwedge(1+C_s)\Psi_H\rangle}{A}-1\right|
       \le \exp(V w(x_s)/1000)-1 .}                                 \tag{5}
$$
This uses the entire displaced plane before applying
the estimate. A bound on the undressed error in
absolute Hilbert norm would lose the factor in (4).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
