# Positive complete lines and the physical massive covariance

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

Use [Start](start.md) throughout. Use the chiral paired
coordinates of [Words §§1–3](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
with $C=-J_{\rm spin}\Gamma$, $J_{12}=1$ in each pair.
Take $0\le m<1$.

## 1. The ket on every rank

For the signed pair $Z_\sigma(x)$ use the sum over all
three colors of $\sigma X_1 X_2$ in that chirality at that site.
The whole mass factor is
$$
 U_m=\exp\{-m X^TCX/2\}
     =\prod_{\ell}(1+m\sigma_\ell X_{\ell,1}X_{\ell,2}).
$$
The product is on **all** microscopic coordinate lines. It commutes
with $X$. Keep the order when using adjoints. For source arguments
on the original fermion the rule of Words (4) is
$$
 e^{\eta^TC^{-1}\eta/2}\Phi(U_m\Psi;\sqrt{1-m}\,\eta).
                                                                    \tag{1}
$$
The ket with **unscaled** source on $U_m\Psi$ is a useful intermediate.
For its undivided coefficients on arbitrary ordered rows write $W_m$.
Its empty coefficient is $p_m$. This identity with the specified
orientation is polynomial before the source scaling. It includes
the strata of the original kernel, with all their line signs.

Write $E_c$ for a whole singular space of $D$. By
[Mass §§1–3](../overlap_adjoint_20261205/spectral_mass.md),
$D$ is normal, $\operatorname{Re}D=D^*D$ and each nonreal eigenvalue
has even complex multiplicity. The singular height and vacuum are
$$
 d_c^2=c^2+m^2(1-c^2),\qquad
 p_m=m^{\dim_\mathbb C\ker D/2}
      \prod_{0<c<1}(d_c^2)^{\operatorname{rank}_\mathbb C E_c/4}.
                                                                    \tag{2}
$$
The rank in the product includes both conjugate eigenspaces.
The orientation follows also by evaluation at $m=1$. For $0<m<1$
the heights $d_c$ increase strictly with $c$, including $0,1$.
In particular the massive projector at $m$ is the **whole**
original kernel if present.

For $m>0$, on this determinant line put
$$
 K_m=(1-D)D_m^{-1},\qquad
 D_m^{-1}=1+(1-m)K_m,\qquad
 \operatorname{Re}K_m=mK_m K_m^*,\qquad
 |K_m|E_c=\frac{\sqrt{1-c^2}}{d_c} E_c.                             \tag{3}
$$
Indeed $(1-D)D^*$ is anti-Hermitian and $(1-D)(1-D)^*=1-D^*D$.
In particular $\|K_m\|\le1/m$. The unscaled centered two-source
matrix is $K_m C^{-1}$ by (1), with vacuum $p_m$. The corresponding
physical centered matrix is $(1-m)K_m C^{-1}$. Each higher
coefficient is the Pfaffian on the requested rows times the same
$p_m$, by the complete Gaussian formula. The unscaled matrix
acts as $C^{-1}/m$ on the original kernel. Any saturated contribution
at zero mass is obtained by the polynomial before division, with
the powers of $m$ in (2) kept. We use no inverse at $m=0$.

## 2. Line estimates at positive mass

For a row $f$ of chirality $\sigma$ let $f'=\bar f J_{\rm spin}$.
Then $C^{-1}(f')^T=\sigma f^*$, and $K_m^*=\Gamma K_m\Gamma$.
The anti-Hermitian part thus has zero diagonal Weyl blocks. With
$P_m(f)=\sigma W_m(f,f')$ we have
$$
 P_m(f)=p_m\,m\|fK_m\|^2\ge0 .
$$
For every row $h$, including rows on the same draw, set
$A^m_c(f,h)=fE_cK_m C^{-1}h^T$. Then
$$
 \begin{aligned}
 \sum_c |A^m_c(f,h)|
 &\le \|fK_m\|\,\|h\|\le\|f\|\|h\|/m,\\
 \mathbb E_m\sum_c |A^m_c(f,h)|
 &\le \sup\|h\|\sqrt{[P_m(f)]_m/m}.                               \tag{4}
 \end{aligned}
$$
Use orthogonality at both ends and Cauchy–Schwarz on the heights,
then on the positive probability $\mathbb E_m$. The unit contact
has corresponding first bound $\|f\|\|h\|$ without $1/m$.
The projectors are compatible with the skew form by
$CE_c=E_c^T C$, from $CD=D^TC$ and the expression for
$\operatorname{Re}D$. Hence distinct heights on two ends give
zero and one may take either order of the ends. These statements
apply to repeated heights without a choice of basis.

## 3. Keeping the entire coefficient vector

We need a positive bound on the norm of the massive retained
vector on each history. The massless *equality* of the norm with
a linear reading cannot just be reused. Even on one retained
line an empty coefficient $p>0$ and a signed complete coefficient
$q>0$ give $\sqrt{p^2+q^2}<p+q$.

Here is the needed replacement. On a fixed history take any
finite list of paired chiral rows, such as all the output lines
on $B=B_{s,N}$. Use
[Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md),
[Norm (1)–(2)](../overlap_adjoint_20261205/overlap_division_variation_dec24.md)
and [Retained (1)–(2)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md).
Expand $U_m$ on subsets $S$ of microscopic lines. First fix $S$
and append those signed complete lines to the word. In Norm (1)
use an independent strength for every appended line. Take the
coefficient of the **square** of every such strength. On the
left both slots of each appended line must occur. On the right
each of the two factors must contain every appended line, and
there are no other assignments. Thus all three cited identities
still hold for this fixed-$S$ ket, with
$P(A)$ replaced by $P(A\cup S)$. Here union appends labels,
even if the corresponding rows coincide. The positive sign of
all the complete readings is the one in Square. This argument
needs no independence of the given rows.

Let $T^m_{I,s}$ be the unscaled coefficient vector with microscopic
list $I$ followed by all available output slots, $T^m_s=T^m_{\varnothing,s}$,
and $\xi_s$ the complete-line row of Norm (2). Let $P_{m,s}(I)$
sum the signed complete readings over all subsets of the output
lines with the complete lines for the chiral list $I$ compulsory.
By expansion,
$$
 P_{m,s}(I)=\sum_S m^{|S|}\sum_{D'\subseteq\mathcal L_s}
                            P(I\cup D'\cup S)\ge0 .
$$
Triangle inequality over $S$ and Cauchy–Schwarz in the same
weights $m^{|S|}$ give
$$
 \begin{aligned}
 p_m\le\|T^m_s\|&\le P_{m,s}(\varnothing)
                      =\langle\xi_s,T^m_s\rangle ,\\
 \|T^m_{I,s}\|&\le\sum_{A\subseteq I}
             \sqrt{P_{m,s}(A)P_{m,s}(I\setminus A)} .              \tag{5}
 \end{aligned}
$$
In particular $P_m(f)\le P_{m,s}(f)$ and each event can be
retained in both integrated factors. A color on a fixed microscopic
line may be bounded by its color sum. Multiplying all centered
source rows by $\sqrt{1-m}$ just weights the $k$-slot coefficient
by $(1-m)^{k/2}$.

For any chiral output row $e$, put $e'=\bar e J_{\rm spin}$ and
write $\zeta$ for the exterior output. Apply
[Local (7)](../overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md)
at fixed $S$. Its proof uses only the norm identity with an
independent line strength and equality of the two single
occupation norms. The latter holds by the paired antiunitary,
which preserves the appended complete lines. Equivalently,
the two single *squared* norms sum to $2P_0P_1$ by the linear
coefficient in the strength, and are equal by pairing.
The same triangle and Cauchy–Schwarz argument gives
$$
 \|(e\zeta) T^m_s\|^2
 \le P_{m,s}(\varnothing)
    \langle\xi_s,\sigma(e\zeta)(e'\zeta)T^m_s\rangle .              \tag{6}
$$
Both factors are nonnegative. For the physical scaling of the
output in (1) the left norm only decreases, since the degree
before the exterior multiplication is nonnegative.
We will use the positive measure
$$
                 d\nu_m=P_{m,s}(\varnothing)d\mu/\mathcal Z_m
$$
in place of the variation of the output. It dominates that
variation and is itself a **linear** reading of the unscaled
coefficient vector. This distinction permits the later cancellations
in long measured links.
