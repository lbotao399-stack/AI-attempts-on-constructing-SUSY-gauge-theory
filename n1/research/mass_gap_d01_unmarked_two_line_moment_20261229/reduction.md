# The opposite sharp comparison from one unmarked moment

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2, XuGap U08–U09.
Li Botao, operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.
Links refer to the
[input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/94c709618bbb124c310720f6993da65fc3ba2565).

## 1. Conventions

Use all conventions, hypotheses, brackets and limits of
[Lines §§1–2](../mass_gap_d01_sharp_lines_20261229/sharp_lines.md),
blob **b64c7b4ddf3110781e0f5daa069daf546a54ccb4**, and
[Mixed §1](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md),
blob **c22a173acabe5ce4105ffd4e25899313eece8365**, including the
November inputs cited there. In particular $q=a_N/\beta_N$, the
bracket integrates before the vacuum Pfaffian with one original
divisor, $P_N$ is polynomial in $x_N$, and $\epsilon_N$ is smaller
than every inverse polynomial.

Take $f$ from the plus rows of $F=B-T$ and $w$ from the minus rows of
$B$, $F$ or $T$. The other orientation follows by reflection. Put
$$
 Z_{cd}=\mathcal W_s(fE_c,wE_d),\qquad
 {\cal D}(f,w)=\sum_{c,d\ge0}\|Z_{cd}\| .
$$
On the full-column stratum use the frame $B=(H;h)$ of Lines §2 and
$f=g+\tau H$, $g\Pi=0$. With $A=h_+Xh_-^T$ recall
$$
 D_+=(1+AA^\dagger)^{-1/2},\quad D_-=(1+A^\dagger A)^{-1/2},\quad
 U=Xh_-^TD_-,\quad V=D_+h_+X,\quad z=gU,\quad
 R=X-Xh_-^TA^\dagger D_+^2h_+X .
$$
Fix $0<b\le1/2$ with $q/b\le P_N$, for instance the physical height
$a_N b_{\rm phys}$. Let $E_b=\sum_{0<c<b}E_c$. All matrix norms are
Hilbert–Schmidt norms. Define
$$
 \mathcal M_b=\left[\mathbf1_{\{B\Pi\ {\rm full}\}}\,
          \Lambda\,q^2\,\|E_bRE_b^T\|^2\right].
$$

## 2. The row identity on a sharp height

For $0<c<b$ the operator $X$ is invertible on the range of $E_c$,
since the centered inverse has the factor $\sqrt{1-c^2}/c$ there.
Write $X^{-1}$ for this inverse. It intertwines the projections.
We claim
$$
 \boxed{\displaystyle
  fE_c=\left(gRX^{-1}+\xi\right)E_c,\qquad
  \xi=zA^\dagger D_+h_++\tau H_+ ,\qquad 0<c<b .}                 \tag{1}
$$
Since $D_-^{-1}A^\dagger=A^\dagger D_+^{-1}$, the definition of $R$ gives
$$
 gX=gR+gUD_-^{-1}A^\dagger D_+^2h_+X
   =gR+zA^\dagger D_+h_+X .
$$
Add $\tau H_+X$ and multiply on the right by $E_c^TX^{-1}$.
This is (1). The part $\xi$ is a combination of rows of $B$. Only the
part $gR$ contains the discrepancy in a form that is not a retained row.

We also use
$$
 X^{-1}E_cR=E_c^T\left(1-h_-^TA^\dagger D_+V\right),\qquad
 \|A^\dagger D_+\|_{\rm op}\le1 ,                                  \tag{2}
$$
which follows from $X^{-1}X=1$ on this space and $D_+h_+X=V$.

## 3. A pointwise bound

For opposite chiralities and positive heights the ket $Z_{cd}$ is
$\Lambda$ times the orthogonal sum of the vacuum component
$fE_cRE_d^Tw^T$ and a two-excitation component of norm
$\|fE_cU\|\|VE_d^Tw^T\|$, as in Lines §6 and Mixed §3. At every draw
on the full-column stratum,
$$
 \boxed{\displaystyle
 \begin{aligned}
 \sum_{0<c,d<b}\|Z_{cd}\|\le\
   &\Lambda J_fJ'_w
   +\Lambda\|w\|\,\|gR\|\left(1+\|h_-\|\|V\|\right)\\
   &+\Lambda\|w\|\left(\|z\|\|h_+\|+\|\tau\|\|H_+\|\right)
                      \|E_bRE_b^T\| ,
 \end{aligned}}                                                    \tag{3}
$$
with $J_f=\sum_{c>0}\|fE_cU\|$ and $J'_w=\sum_{d>0}\|VE_d^Tw^T\|$.

The two-excitation components give the first term. In the vacuum
component insert (1) and then (2). It is the sum of
$$
 gR\,E_c^TE_d^Tw^T,\qquad
 -\,gR\,E_c^Th_-^T(A^\dagger D_+)VE_d^Tw^T,\qquad
 \xi E_cRE_d^Tw^T .
$$

* The first vanishes for $c\ne d$. Cauchy–Schwarz on the mutually
  orthogonal projections bounds its sum by $\|gR\|\|w\|$.
* The second factors. Its double sum is at most
  $\sum_c\|gRE_c^Th_-^T\|\sum_d\|VE_d^Tw^T\|\le\|gR\|\|h_-\|\|V\|\|w\|$,
  using $\sum_c\|LE_cM\|\le\|L\|\|M\|$ twice.
* For the third use Cauchy–Schwarz over the pairs $(c,d)$,
  $$
   \sum_{c,d}\|\xi E_c\|\|E_cRE_d^T\|\|E_d^Tw^T\|
   \le\left(\sum_{c,d}\|\xi E_c\|^2\|wE_d\|^2\right)^{1/2}
      \left(\sum_{c,d}\|E_cRE_d^T\|^2\right)^{1/2}
   \le\|\xi\|\|w\|\|E_bRE_b^T\| ,
  $$
  and $\|\xi\|\le\|z\|\|h_+\|+\|\tau\|\|H_+\|$.

This proves (3). Whole eigenspaces are used throughout, so ties need no
choice of basis. Nothing is assumed on the rank below $b$, on spacings
between heights, or on the size of $A$ or $R$. For large $A$ the third
term does not contain $\|A\|$: the factor $A^\dagger$ in $\xi$ comes with
$D_+$. This is the reason for keeping $\xi$ as a row instead of
bounding the discrepancy response by $\|gX\|$.

## 4. The original bracket

The row norms satisfy $\|w\|+\|h\|+\|H\|\le\sqrt q\,P_N$ by
[Defect (1)](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md).
The following are Lines (3), (8) and Mixed (8), (10):
$$
 \begin{gathered}
 [\Lambda(1+q\|V\|^2)]\le P_N,\qquad
 [\Lambda q\|gR\|^2]+[\Lambda\|z\|^2]+[\Lambda\|\tau\|^2]\le\epsilon_N,\\
 [\Lambda J_f^2]\le\epsilon_N,\qquad [\Lambda(J'_w)^2]\le P_N .
 \end{gathered}                                                    \tag{4}
$$
Here $\Lambda\|z\|^2$ and $\Lambda\|\tau\|^2$ are each at most $P_s(f)$.
Apply Cauchy–Schwarz in the bracket to each term of (3).

* First term: at most $\epsilon_N$ by the last two bounds.
* Second term: at most
  $P_N[\Lambda q\|gR\|^2]^{1/2}[\Lambda(1+q\|V\|^2)]^{1/2}\le\epsilon_N$.
* Third term: $\|w\|\|h_+\|$ and $\|w\|\|H_+\|$ supply the factor $q$,
  so it is at most
  $P_N[\Lambda(\|z\|^2+\|\tau\|^2)]^{1/2}\mathcal M_b^{1/2}
     \le\epsilon_N\mathcal M_b^{1/2}$.

If $\max(c,d)\ge b$ the weight in Mixed (1) is one, so those heights
cost $\epsilon_N$, including the pairs with a zero height. On the
deficient stratum both-positive kets vanish. The remaining pairs have
a zero height. The star sums of Mixed (7) are rapid, and
$$
 Z_{0d}=Z_{*d}-\sum_{c>0}Z_{cd},\qquad
 Z_{c0}=Z_{c*}-\sum_{d>0}Z_{cd},\qquad
 Z_{00}=Z_{*0}-\sum_{c>0}Z_{c0}
$$
bound them by the stars and the positive pairs. We obtain
$$
 \boxed{\displaystyle
   [{\cal D}(f,w)]\le\epsilon_N\left(1+\mathcal M_b^{1/2}\right) .}  \tag{5}
$$
Consequently, if $\mathcal M_b\le P_N$ in both orientations, then
$[{\cal D}(f,w)]\le\epsilon_N$, and telescoping the two slots gives the
same bound for the difference of the $B,B$ and $T,T$ words. The sum is
over the norms of the whole retained kets, before the gauge integral,
so arbitrary joint partitions and multipliers of modulus at most one
are allowed.

All terms are nonnegative. Hence (5) also holds with the indicator of
any measurable event $G$ in ${\cal D}$ and in $\mathcal M_b$. An event on
which the comparison is already known can be removed first. On the rest
one needs a polynomial bound for the restricted moment, without a mark
and without a small factor.

## 5. A positive source for the moment

Let $e$ and $e'$ run over paired orthonormal bases of the ranges of
$E_b$ in the plus and minus chiralities. They annihilate the kernel.
For two such lines the excitation components have opposite charges.
Summing the squared ket norms over the four choices of partners and
using [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
gives
$2\Lambda P_s(e,e')+2P_s(e)P_s(e')\le4\Lambda P_s(e,e')$, by the
supermultiplicativity quoted in Lines §2. The vacuum components are part
of the left side. Therefore
$$
 \mathcal M_b\le4\left[q^2\sum_{e,e'}P_s(e,e')\right].               \tag{6}
$$
The complete sum does not depend on the bases. The restriction to $E_b$
matters. Over all microscopic lines the same sum contains the
short-distance contribution of the high modes, of order $a_N^{-4}q^2$ at
fixed volume in the free case, which is not polynomial in $x_N$.

For $f\Pi=0$ only $c\ne d$ is needed in $\mathcal M_b$. Indeed
Mixed (13) and the display following it reduce the comparison to the
pairs $c\ne d$, $c,d>0$, up to rapid terms, and the proof of (3) applies
to that set of pairs. In particular one positive height below $b$ costs
nothing, in agreement with Mixed (2).

## 6. Scope

The proof uses the one-probe estimates in (4) and finite algebra. It
gives no bound on $\mathcal M_b$. The examples of Mixed §5 satisfy the
one-probe estimates and have $\mathcal M_b\sim s^2$ with $s$ larger than
every polynomial, and the comparison fails there. So the hypothesis
cannot be dropped at this level of generality.

The weighted site sources in the
[two-site countermodel](../overlap_d01_actual_Hardy_resonance_packets116_124_dec29/d01-algebraic-weighted-source-oblique-countermodel-two-site-poor-directions-dec29.md)
do not bound $\mathcal M_b$ either. That model embeds the first example,
and its spatial weight removes the coincident sites which carry the
projected moment.

The estimate concerns two independently sharp slots on the full retained
output. The extra positive high slots of Lines §6 can be added at the
cost stated there. No claim is made for three or more unrestricted sharp
slots, for a sharp row inside an equation contact, or for the mass gap.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
