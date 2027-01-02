# Reading profiles and transporting counterterms

OpenAI Codex, 2027-01-01. Use [jets](jets.md),
[the ordered profile norm §5](../../research/overlap_adjoint_20261205/overlap_composite_step_dec25.md)
and [the inverse maps §§3–4](../../research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md).
All entries, including scalar increments until extraction,
keep the ancestors of the original arguments. A change of
observation order only restricts the test ball.

## 1. A vanishing reading

Set $\rho_s=b_s^2 a_s$, so $1/L\le\rho_{s+1}/\rho_s\le4/L$
and $b_s a_s\le C M_{0,s}^{-19/20}$ by orders §4. For a joint
profile $\Phi$ take
\[
  \max_m\sup_{\bf x}\rho_s^m
          \sum_{d_1,\ldots,d_m}|\partial_{d_1}\cdots\partial_{d_m}\Phi|.
\]
Each $d$ selects a position and axis. Limit the number of
occurrences of each position to its specified order. Take the
supremum on the box hull of all descendants on the short
lift with the spin transitions, or globally if the lift fails.
Use the dual unit-ball supremum inside each entry of the
rooted sum with exponent two. A product on disjoint lists
has cost bounded by the product of the two costs. Indeed for
a fixed derivative order on the second list, pull a signed
sum of its derivatives into the first functional. Each ordered
concatenation occurs once in the input norm. The chain rule
on a diagonal is bounded by the same ordered sum.

Let $\ell_s^{[\alpha]}=\prod_{i,\mu}
 ((x_i-z)_\mu/\rho_s)^{\alpha_{i\mu}}/\alpha_{i\mu}!$
at the central site $z=a_s o$ of the root.
Use $\mathcal P G=(P_w G(\ell_s^{[\alpha]}))_{w+|\alpha|\le\bar w}$
for eligible top $\bar w$ of the output parity. For one column of
weight $w$ take $j_w=w-w_0+1$ derivatives on its profile. For
a list allow at least $\bar w-w_0+1$ per position if nonempty.
With no readings for $\bar w<w_0$, one has
\[
 \mathcal P G=0\quad\Longrightarrow\quad
 \|T_s G\|+|v_s(G)|\le C_j L^{-\max(\bar w+1,w_0)}\|G\|.            \tag{1}
\]
Use one prescribed child. On the common lift expand a parent
test at that child through degree $\bar w-w_0$. The coefficient
at total degree $i$ in child units costs at most $(4/L)^i$.
The corresponding numerical array has zero readings through
$\bar w-i$. Use jets (1) one higher. The remainder for
$m=\bar w-w_0+1$ in child norm costs
$C_j(1+n)^m(4/L)^m$ on a cover of size $n$ since the descendant
diameter is $\le C(1+n)b_{s+1}a_{s+1}$. Expand each derivative
of total order below $m$ and bound higher ones directly with
their scale powers. Apply jets (1) at $w_0$ to the remainder.
Use the spare cover for these polynomial costs and the long
and forced bounds of jets §3 elsewhere. The short cancellation
uses one numerical polynomial for all entries at a root before
the absolute estimates. This proves (1).

## 2. A single family independent of the final word

Start at the bare or measured level with the right inverses
of jets §2 times the profile value. Choose the same placements
on the complete lists before inspecting the insertion weight.
Average the root of a joined term only over its incident labels.
For each eligible $w$ require
$P_{w'}D_s^{(w)}(\ell_s^{[\alpha]})=\delta_{(w',\alpha),(w,0)}I$
through total order $w$. Determine the columns by
\[
 B_s^{(w),o}(f)=L^{-4}\sum_{u\mapsto o} T_s D_{s+1}^{(w),u}(f)
   =\sum_{w'+|\gamma|\le w} D_s^{(w'),o}
       (\rho_s^{|\gamma|}\partial^\gamma f)\,A_s^{w;w',\gamma}.    \tag{2}
\]
At an AP seam carry the signed orientation on the parent edge.
Translation by one parent translates every finer argument by
a corresponding multiple, so the matrices are independent of
the root. Translation between individual offsets is unnecessary.

Induct in weight, then descend through eligible levels.
Read (2) in increasing total order $w'+|\alpha|$ on
$\ell_s^{[\alpha]}$. The multiplier of $A_s^{w;v,\gamma}$
vanishes unless $\gamma\le\alpha$, and otherwise equals
$P_{w'}D_s^{(v)}(\ell_s^{[\alpha-\gamma]})$. At equal total
order this is the identity only for identical pairs. Higher
unknowns have zero multiplier. All strict lower terms already
use constructed columns. This determines the numerical matrices.

A parent monomial is a sum of child monomials of degrees $i$
with coefficients bounded by $C_j(4/L)^i$, since the shift
is $O(a_s)$. At $i>0$ use the lower readings in the second
line of jets (1) at weight $w-i+1$, as all tests in question
have weight $\le w-i$. Their cost with the coefficient is
$C_j K(j)L^{-w-2}$ for incoming column bound $K(j)$.
At $i=0$ the only leading term is $L^{-w}H_w$ on the top
block. The finite triangular elimination therefore gives
\[
 \|L^w A_s^{w;w',\gamma}
        -\delta_{(w',\gamma),(w,0)} H_w\|\le L^{-.9}               \tag{3}
\]
after choosing $L$ beyond the pre-ratio constants. The top
inverse costs at most $2 L^w\|H_w^{-1}\|$ with typewise
$\|H_w^{-1}\|\le2^k$.

For the full norm use (1) after subtracting the compact
representative times the profile at the child, whose remaining
readings through $w$ vanish. Thus
$L^w\|B_s^{(w)}\|\le C_j(1+K(j)/L)$. Subtract the lower
terms in (2) and apply the top inverse. This defines
$D_s^{(w)}$ with the required readings. Its norm costs
$C_j^*(1+K(j)/L+K(J_s)L^{-.9})$, with $C_j^*$ independent
of the bounds $K$. The lower profiles use
$j_{w'}+|\gamma|\le j_w$. Choose $K(i)$ above the raw bound
and $4\max(C_i^*,C_{i+1}^*)$ before increasing the two
neighboring ratios for this induction and (3). This is
compatible with tangent §1 at the lowest even weight.

## 3. Diagonal terms and a second start

For a fixed list and eligible maximum $\bar w$ use one copy
of $V_w$ for each $w+|\alpha|\le\bar w$ with the maximum norm.
Define
\[
 \mathcal D_s v(\Phi)=\sum_{w,\alpha}D_s^{(w)}
     (\rho_s^{|\alpha|}(\partial^\alpha\Phi)^\Delta)v_{w,\alpha},
 \quad f^\Delta(x)=f(x,\ldots,x).
\]
The ordered test rule bounds the lift. Reading it on the
divided monomials gives a triangular matrix with identity
diagonal by §2. In particular $\mathcal P\mathcal D_s$ and
its inverse have pre-ratio bounds for lists of length at
most $J_s$. The child average of the lift equals
$\mathcal D_s\mathcal M_s$. For $\pi$ summing indices over
positions the chain rule gives
\[
  (\mathcal M_s v)_{w',\alpha}=\sum_{w,\gamma\le\alpha}
  (\rho_{s+1}/\rho_s)^{|\gamma|}
  \frac{\pi(\alpha-\gamma)!}{(\alpha-\gamma)!}
     A_s^{w;w',\pi(\alpha-\gamma)}v_{w,\gamma},                    \tag{4}
\]
with unlisted matrices zero. Factor $L^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}$
from each **column**. The remaining matrix is within
$C_j L^{-.9}$ of the direct sum of $H_w$ by (3). Its inverse
is bounded by $2\max_w\|H_w^{-1}\|$. The inverse column factors
act on the left and cost at most $L^{\bar w}$.

Put $\mathcal L_{s,i}=M_{i,s}^{-4}
\mathcal M_{s-1}^{-1}\cdots\mathcal M_i^{-1}$. Compare births
at $N$ and $t<N$ on the same unmarked history, with
$\omega_s=M_{s,t-1}^{-1/20}$ for $s<t$. Then
\[
 \|\mathcal L_{s,i}\|\le C_{\epsilon,I}M_{i,s}^{\bar w-4+\epsilon},
 \qquad
 \|\Delta\mathcal L_{s,i}\|\le
         C_{\epsilon,I}M_{i,s}^{\bar w-4+\epsilon}\omega_s.         \tag{5}
\]
The first holds also through the starting level. To prove the
difference estimate, at $t-1$ use separate bounds. At $s<t-1$
align supports and decisions as in matching §2. Readings
through $w$ vanish on the difference of the two columns.
By (1) and subtraction of the triangular equations,
\[
 \|\Delta D_s^{(w)}\|+L^w\max_{w',\gamma}\|\Delta A_s^{w;w',\gamma}\|
 \le C_j\left(L^{-1}\|\Delta D_{s+1}^{(w)}\|
           +L^{-.9}\max_{v<w}\|\Delta D_s^{(v)}\|\right).
\]
A changed lower multiplier always accompanies a nontop block.
Spare cover permits reading the same estimate. Choose bounds
$B_i$ covering separate start estimates at both neighbors.
Impose $C_j(L^{-19/20}B_j+L^{-.9}B_{J_s})\le B_{J_s}$.
Induction gives $B_{J_s}\omega_s$ for the left side, hence
$C_{J_s}\omega_s$ on changes of the lift and its reading inverse.
The inverse difference identity on the scaled (4) now bounds
$L^{-4}\mathcal M_s^{-1}$ by $L^{\bar w-4+1/(100j)}$ and
its change by this times $\omega_s$, enlarging $L(j)$ for
the finite pre-ratio list. The excess exponent is eventually
below any $\epsilon>0$. Earlier factors cost one finite
constant. Telescope the ordered product, using
$\sum_{i\le l<s}\omega_l\le\omega_s/(3^{1/20}-1)$.
This proves (5) without accumulating endpoint constants.
