# Transfer before the gauge integral

OpenAI Codex, 2027-01-01. Baseline arguments used here are
[occupied words](../../research/overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
with the [annihilation correction](../../research/overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md),
[the chain](../../research/overlap_adjoint_20261205/overlap_occupied_chain_dec24.md)
and [rectangular transfer](../../research/overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md).
This is the single octet Majorana calculation with four AP seams.

## 1. The entire source polynomial

Take $\mathcal F=\bigwedge\mathbb C^{32V}$ with original ordered
slots and CAR columns $a^\dagger,a$. Use $P_\pm=(1\pm\Gamma)/2$,
$P=(1+\mathrm{sign}\,H)/2$ and $J$ of [finite](finite.md). Write
$\Psi_R$ for the wedge on a quaternionic orthogonal projection $R$,
in orthonormal pairs $(u,-J\bar u)$. For paired columns $W$,
$W^*J\bar W$ has consecutive blocks $J_2$ with upper entry 1,
so the top Pfaffian is one independently of the basis. This fixes
the empty wedge too. Put $\Omega=\Psi_{P_+}$ and
\[
 X=P_+Ja^\dagger+P_-a,\quad X-C^{-1}X^\dagger=a+Ja^\dagger ,
 \qquad [\eta_I]\Phi(v)=\langle\Omega,X_{i_1}\cdots X_{i_k}v\rangle
\]
for increasing $I$, with componentwise adjoints. In particular
$X_i\Omega=0$. The CAR for the $X$ imply that the reversed adjoint
words on $\Omega$ are an orthonormal basis. Thus $\Phi$ is a linear
isometry onto all coefficient arrays. For the original positive
exponent and ordered measure one has
\[
 Z(U,\eta)=\int d\lambda\,e^{\lambda^T CD\lambda/2+\eta^T\lambda}
          = e^{\eta^TC^{-1}\eta/2}\Phi(\Psi_P;\eta).                \tag{1}
\]
This includes every coefficient when the constant one vanishes.

Indeed $D=P_+P+P_-(1-P)$. In a paired eigenbasis of $P_+PP_+$
a plus eigenline of eigenvalue $c^2\in(0,1)$ corresponds to the
minus line $P_-Pu/(cs)$ with $s^2=1-c^2$, $c,s>0$. These lines
are orthonormal by $P^2=P$. Eigenlines at zero or one decouple,
and the unused minus space splits into filled and empty lines.
On a mixed pair of lines $D$ has scalar blocks $(c^2,cs;-cs,c^2)$.
After removing the contact its Gaussian, divided by the block
$\operatorname{Pf} C$, has coefficients $c^2,csJ_2,-s^2$ in
degrees zero, mixed two and four, zero in same-type degree two.
These follow by inversion of this block, or by expanding
$c^2|12\rangle+cs(|14\rangle-|23\rangle)+s^2|34\rangle$
against the filled plus bra with $X=(a_2^\dagger,-a_1^\dagger,
a_3,a_4)$. A matched isolated pair gives one. Empty plus and
filled minus mismatches give $+\eta_1\eta_2$ and $-\eta_1\eta_2$
respectively, by saturating both slots. Both derivations multiply
over whole even blocks. The product of the Pfaffian divisors in
the new order cancels the basis determinant since the original
$\operatorname{Pf} C=1$ for eight colors. This proves (1).
The exact selection on a nonzero centered coefficient is
\[
  k_+-k_-=16V-\mathrm{rank}_{\mathbb C}P=\nu .
\]
In the vacuum this is zero modulo **six** by [flux §§1–5](flux.md).
Only differences of ranks relative to the specified plus spaces
are used. A single site's plus rank 16 is not divisible by six.

An arbitrary mass multiplication $m$ with $\|m\|_\infty<1$ gives
$D_m=m+\sqrt{1-m}D\sqrt{1-m}$ and replaces the centered polynomial by
\[
  \Phi\big(e^{-X^TCmX/2}\Psi_P;\sqrt{1-m}\,\eta\big).
\]
In fact add an independent field with quadratic matrix $-C$ and
normalized integral. Its sum with $\lambda$ has the centered
polynomial. Coupling the sum by $Cm$ and integrating the extra field
leaves $C(D+m/(1-m))$, source scaled by $(1-m)^{-1}$ and contact
$-C^{-1}(1-m)^{-1}$. Substitute $\sqrt{1-m}\,\lambda$ for the
remaining field and $\sqrt{1-m}\,\eta$ for the initial source.
The Jacobian cancels $\det\sqrt{1-m}$ from the extra Pfaffian.
Moving the two sources past fields gives the minus in the $X$ pair.
This also fixes mass derivatives of all uncentered sources. At
constant mass this is precisely the original $D_m$. The two mass
vertices have charges $2,-2$ modulo six. In particular a pair of
equal charges has charge $\mp2$ modulo six, **not** zero.

## 2. Physical and auxiliary columns

For any full source density at width $b=3^j$ write
$Z_b=e^{d_b\eta^TC^{-1}\eta/2}\Phi(v_b;\eta)$,
$d_b=(1+b^{-1})/2$. This is reversible by complementary wedges.
For a real spin-blind substitution $S$ define
$\Phi(\mathcal C_S v;\eta)=\Phi(v;S^T\eta)$.
The [physical step](block.md) has $S=Q/\sqrt3$ because
$d_b/3+1/3=d_{3b}$, with the full kernel normalization
$3^{-16 V_c}$. In degree $k$ of $\Phi$ the map has norm
$\le3^{-k/2}$ by the coisometry, and it preserves the empty coefficient
on every ket. Rescaling the argument by $d_b^{-1/2}$ gives unit
contact and, through scale $L$, column $\sqrt{(b+1)/(Lb+1)}Q_L$
with the actual composed transports. Undo the rescaling on each
measured argument.

In unrescaled units use $\mathrm i(X-d_b C^{-1} X^\dagger)$ for
a field in a word acting from the rightmost field first. To see
this, commute each adjoint to the left. Its contraction with an
earlier $X_i$ yields $d_b(C^{-1})_{ij}$ and the permutation sign,
and the unpaired adjoint kills the bra. For even total degree $k$
the field-order sign is $\mathrm i^k$. Starting even, include this
factor per field throughout, including across an odd cut. To recover
the ordinary polynomial for a ket carrying $l$ previous fields,
multiply the carried ket by $\mathrm i^{l\bmod2}$ since only future
degrees $k\equiv l\bmod 2$ contribute and their coefficient signs
are $\mathrm i^{k-(k\bmod2)}$. Across scales $b\le b'$ the earlier
source contact propagates as
$d_b\sqrt{b/b'}\,Q_{b'}Q_b^T C^{-1}$. This follows by pulling a
later $X$ through the substitution. It is the sum of the original
contact and the shared noise in block §2. A permutation to time of
formation uses the sign of the actual odd permutation. These rules
also apply to linear combinations with equation rows and to their
separately specified self-contact subtractions.

For an auxiliary sequence, e.g. the fourfold smooth column on
[the same clipped field](repair.md), the only required identity
on the vacuum is preservation of the bra. Allow a wave parameter
by scaling each column by $e^{z/2}$, multiplying degree $k$ by
$e^{zk/2}$. At held terminal links write $B$ for the ordered
product of all these columns with the coarsest on the left.
For arbitrary terminal $\xi$ the reading on the integrated input is
\[
 \int d\nu_U\sum_I \overline{[\eta_I]\Phi(\xi;\eta)}\,
 [\eta_I]\left(e^{-\eta^TBC^{-1}B^T\eta/2}Z(V,B^T\eta)\right).       \tag{2}
\]
Here $d\nu_U$ contains all finer Haar variables, original gauge
weight, tags and normalized transition densities including the last
density at $U$. Equation (2) is just composition of substitutions
and (1), valid before any nonvanishing proof. Pairing with $\Omega$
and integrating the terminal links removes all the auxiliary
kernels. If physical words are already carried, the same substitution
applies to their centered ket. Replacing an actual measured path
inside an insertion is not justified by this observation.

## 3. Compression on a rectangular array

Write $F,G$ for the fine and coarse one-particle spaces, with
the obvious plus/minus subscripts. Define maps into $F_+\oplus G_-$
by $A_F u=(u_+,Su_-)$, $A_G t=(S^*t_+,t_-)$. Here the starred
column is transposed before a complex wave is applied. Both
columns acquire the same analytic multiplier. With paired top
coefficients denoted by brackets,
\[
 [(\mathcal C_S v)\wedge w]=[(\bigwedge A_F)v\wedge
                                      (\bigwedge A_G)w].             \tag{3}
\]
The output degree on a fine wedge of degree $r$ is
$r'=r-16V_F+16V_G$, zero for impossible degrees. Test first with
the full $G_-$ wedge to see the bra. A plus creator passes through
by identifying its images under the two maps. For a minus removal
contract the product one degree above top with $(0,t_-)$.
The two product rules have the same sign since $r-r'$ is even.
This recovers all the $X$-word readings, proving (3) by isometry.
The bra proof also works for singular or zero columns.

Let $P,H'$ denote the chosen fine and coarse occupied projections.
Take $B_0=1+C_0$ with $C_0=(1-P)C_0P$ and set
\[
 A=(A_F B_0|_{\mathrm{ran}P},A_G|_{\ker H'}).
\]
For input $(\bigwedge B_0)\Psi_P$ the $\Psi_{H'}$ coefficient is
zero if $A$ is nonsquare and otherwise $\lambda=\det_{\mathbb C} A$
in paired frames, by (3) with $w=\Psi_{1-H'}$. At real quaternionic
data the determinant is nonnegative by paired singular values and
orientation. On the invertible chart write $A^{-1}=(K,T)^t$ in
component rows and put
\[
 Y=-TA_GH',\quad M=B_0 K A_F,\quad E_h=B_0 K A_G H',
 \qquad E_p^*=TA_F.
\]
Eliminate occupied input columns in (3). The remaining test matrix
is $TA_G=1-H'-Y$, exactly the result of eliminating the occupied
columns of $(1+Y)$ in the output. Thus the full output is
$\lambda\bigwedge(1+Y)\Psi_{H'}$. In the real chart
$\log\lambda=\tfrac12\operatorname{Tr}\log(AA^*)$ and analytic
perturbations add $\operatorname{Tr}\log(1+A^{-1}\delta A)$.
At singularity always use (3).

For preceding canonical letters a creator at $x$ followed by a
removal at $y$ contracts to $y^* M x$, the reversed pair to
$y^*(1-M)x$, and same types to zero. Open creators have argument
$E_p^*x$ and open removals $E_h^*y$. Indeed $M$ projects onto
$B_0\mathrm{ran}P$. The creation at $Mx$ and removal at
$(1-M^*)y$ kill the input and give the stated contractions on
moving right. The rest pass through by
$A_F(1-M)=A_G T A_F$ and contraction of (3) with $K^*B_0^*y$.
Open letters anticommute. Continue the resulting linear coefficients
holomorphically. Under $B_0\mapsto(1+tD')B_0$, differentiation gives
$\dot{\log\lambda}=\operatorname{Tr}(M D')$ and
$\dot Y=E_p^*D'E_h$. These identities require no physical $D^{-1}$.

For an octet free block the scalar determinant is the eighth power
of the spin/spatial determinant with one real color. Permutations
of whole paired columns have positive sign. For nonzero gauge data
use the full determinant. In particular differentiating the scalar
in a color direction uses the actual adjoint trace and cannot be
obtained by multiplying a one-color charged amplitude by eight.
