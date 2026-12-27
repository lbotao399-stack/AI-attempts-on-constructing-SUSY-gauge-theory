# One scheme for the Ward identities of the supercurrents and the stress tensor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E14.2, E16.2, E13.2, E15.2 and E12.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **6c0ee2149149fa2def295056cd51bef0845e75e8**. Use
[the numbers note](overlap_ward_numbers_dec26.md),
blob **104952de812bf6e26c15c6c6e9cc9f2222f0ff49**,
[its independent exact audit](overlap_ward_numbers_exact_audit_dec26.md),
blob **658bfd36cfc0953c232cd3e34042e20db7547cdf**,
[the contacts note](overlap_current_contacts_dec26.md),
blob **45912f1080e1fef6680f00a638a5fa509117777d**,
[the note on coinciding points](overlap_coinciding_ward_dec25.md),
blob **f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**,
[the generation note](overlap_generation_dec26.md),
blob **665ec8161370442f24ec4a74efc49f2925192fb7**,
[the algebra note](overlap_supercharge_algebra_dec25.md),
blob **5d6e73239bb2937d3225e85794f27910c7446791**,
[the sign note](overlap_vacuum_energy_sign_dec25.md),
blob **34a5280c8dd0e809cd45a65cf7f89ff23acee80f**,
[the note on translations](overlap_antiperiodic_states_dec25.md),
blob **29703740ecaae04097e2ee4d223ae7b8436f0ae7**,
[the cone note](overlap_forward_cone_dec26.md),
blob **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**, and
[the vacuum energy note](overlap_vacuum_energy_zero_dec26.md),
blob **d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**.

The numbers note removes all numbers from the Ward identities of the two supercurrents $J,\bar J$ inside products
of currents and bilinears. It leaves the stress tensor $\Theta$ aside: a scheme in which the identities of $J$,
$\bar J$ **and** $\Theta$ hold together without numbers is not constructed there. We construct it here.

> **If the vacuum energy density is zero, one finite renormalization by numbers removes all numbers from the Ward
> identities of $J$, $\bar J$ and $\Theta$ at once, for any number of currents and bilinears and at all
> coincidences.** For any vacuum energy density the numbers of the highest and of the lowest order can be removed
> together. The number of the lowest order is the mean value $-e\,\delta_{\mu\nu}$ of $\Theta_{\mu\nu}$.

* *Highest order* (§§2, 3). We compare with free multiplets at short distance. The products with $\Theta$ do not
  drop out now. But the test functions can be chosen such that $\Theta$ is **away from all other labels**. There a
  product with $\Theta$ is a flux of $\bar J$ around $J$. So Theorem 2 of the numbers note is enough.
* *Middle order* (§4). The commutator of the identities of $\Theta$ and of $J$ is a second consistency condition.
  With it the solutions are exactly the changes that respect the identity of $\Theta$. This is a finite statement
  in linear algebra, and it is certified over the rational numbers.
* *Freedom.* In the middle order **one** coefficient is left. The six other coefficients in the numbers note are
  fixed by the identity of $\Theta$.

The numbers in the identities of $J$ or $\Theta$ beside a further $\Theta$ are not treated, and neither are
simultaneous cutoffs. The result is conditional on the packets cited and on their November inputs. The vacuum
energy note gives the hypothesis $e=0$ for almost every coupling in an interval and a suitable sequence of
periods. Spin is antiperiodic on all four axes. No grade is changed here.

## 1. Setting and result

We use §1 of the numbers note, with its equation numbers marked by N.
$j=(\psi,\bar\psi,V,s,\bar s)$ are the sources of $J,\bar J,R,\chi,\bar\chi$, and the symmetric
$h$ is that of $\Theta$. $T$ is the standard scheme of the contacts note, with $T(\Theta\Theta)$
as in Lemma 3 there. $W_0[j]$ and $W_1[h;j]$ are the parts of $\log Z$ of order zero and one in
$h$. The weights are $\frac12$ for $\psi,\bar\psi$, one for $V,s,\bar s$ and for a derivative,
zero for $h$, $-\frac12$ for the odd parameters $\varepsilon=(\varepsilon,\bar\varepsilon)$, and
$-1$ for a vector field $\xi$. $\sigma_K$ is the total weight of the sources of the labels $A_K$.
The two identities are (3N) and (24N),
$$
\begin{aligned}
   S_\varepsilon W_0+W_1[\theta_\varepsilon(j);j]&=a_\varepsilon[j],\\
   W_0[\mathcal T_\xi j]+W_1[\operatorname{sym}\partial\xi;j]&=b_\xi[j].
\end{aligned}                                                                                     \tag{1}
$$
The first is the divergence of $J$ and $\bar J$, and the second that of $\xi^\nu\Theta_{\mu\nu}$.
$F[\mathcal T_\xi j]$ is the derivative of $F$ in the direction $\mathcal T_\xi j$. The operators
$S_\varepsilon$, $\theta_\varepsilon$ and $\mathcal T_\xi$ contain the contacts with a field. They
are fixed and preserve the weight. $a_\varepsilon$ and $b_\xi$ are the numbers. They are local
functionals of weight at most four. For a pair $u=(u_0[j],u_1[h;j])$ of local functionals put
$$
  \mathcal S_\varepsilon u=S_\varepsilon u_0+u_1[\theta_\varepsilon(j);j],\qquad
  \mathcal T_\xi u=u_0[\mathcal T_\xi j]+u_1[\operatorname{sym}\partial\xi;j] .                               \tag{2}
$$
Here $\mathcal T_\xi j$ is the variation of the sources, and the same letter is used for the
operation on functionals. If each term of $u$ has at least two sources, then $u$ defines a finite
renormalization by numbers. It changes $(a,b)$ into $(a+\mathcal Su,\,b+\mathcal Tu)$. It is
covariant if $u$ is covariant under proper signed permutations and charge. No contact with a field
changes.

**Lemma 1.** *$a=a_4+a_2+a_0$ and $b=b_4+b_2$ with parts of weight four, two and zero. $a_0$ is
removed by the change $\Theta_{\mu\nu}\mapsto\Theta_{\mu\nu}-e\,\delta_{\mu\nu}$ of the mean value
of $\Theta$. This does not change $b$, $a_2$ or $a_4$.*

*Proof.* For $a$ see Lemma 1 of the numbers note. A term of $b$ has twice the weight
$-2+n_\psi+n_{\bar\psi}+2(n_V+n_s+n_{\bar s}+k)$ with $k$ derivatives. The charge
$n_{\bar\psi}-n_\psi+2n_s-2n_{\bar s}$ is zero modulo four, and $n_{\bar\psi}+n_V+k+1$ is even by
the inversion. So twice the weight is $-2+2(n_{\bar\psi}+n_V+k)$ modulo four, which is zero. The
weight is not negative, since there is no term with $\xi$ alone. In weight zero
$b_0=\int\xi^\nu B_\nu[j]$ without a derivative. For $\xi$ constant near the support of $j$ the
left side of the second line of (1) is zero. This is the argument for Killing fields in the proof
of Lemma 11 of the numbers note, with $\xi_0$ constant. It needs only the invariance of
$\omega_\infty$ under translations and the fluxes of $\Theta_\nu$, and not $e=0$. So
$\int B_\nu[j]=0$ for all $j$, and $B_\nu=0$ since it has no derivative.

By (23) and (23b) of the algebra note the number in $\bar{\mathsf q}_{\dot\alpha}J_{\nu\alpha}$ is
$m\,t^\nu$, and that in $\mathsf q_\alpha\bar J_{\nu\dot\alpha}$ is the same. In the contacts (3)
of the contacts note the fluxes occur as $a\,t^\rho\Theta_{\nu\rho}$, so the numbers are those of
$\Theta_{\nu\rho}+\frac ma\delta_{\nu\rho}$, and $\frac ma=-e$. On $\mathcal T_\xi$ this change
adds $-e\int\partial\!\cdot\!\xi=0$. Its $u=(0,-e\int\operatorname{tr}h)$ has $\mathcal Su=-a_0$
for both currents, since both numbers are $m\,t^\nu$. $\square$

So with this mean value $-\Theta_{44}$ has the mean value $e$, as an energy density should have.
This is the normalization in §5 of the sign note. It is a one-label number, so it is not one of
the finite renormalizations above, which have at least two sources in each term.

**Theorem 1.** *Let $\omega_\infty$ be a four-space functional of the packets.*

*(a) For any $e$ there is one finite renormalization by numbers, together with the mean value of
Lemma 1, after which $a_\varepsilon[j]$ and $b_\xi[j]$ have weight two only.*

*(b) Let $e=0$. There is one finite renormalization $T^\bullet$ of $T$ by numbers such that for
all currents $J,\bar J$ and bilinears $A_1,\dots,A_n$, all test functions, and all separated words
$W$*
$$
\boxed{\;
\begin{aligned}
 T^\bullet(p\!\cdot\!J_\varepsilon\,A_1\cdots A_n)&=\sum_{\varnothing\ne I\subset\{1..n\}}T^\bullet\big(C_\varepsilon(p;A_I)\,A_{I^c}\big),\\
 T^\bullet(k\!\cdot\!\Theta_\xi\,A_1\cdots A_n)&=\sum_iT^\bullet\big(C_\xi(k;A_i)\,A_{\{i\}^c}\big),\qquad
   C_\xi(k;A)=-(\xi\!\cdot\!P)A+\tfrac12k_\mu\xi^\nu\Sigma_{\mu\nu}A ,
\end{aligned}\;}                                                                                   \tag{3}
$$
*and the first line for $\bar J_{\bar\varepsilon}$. The contacts are those of the contacts note.
There are no numbers. $W_0$ and $W_1$ are invariant under $\operatorname{Spin}(4)$.*

*(c) The changes $u$ of weight two that are invariant under $\operatorname{Spin}(4)$ and keep both
lines of (3) form a space of dimension one. $u_0\ne0$ for $u\neq0$ in it, with the terms of
Theorem 1 (c) of the numbers note.*

Here $\Theta_\xi=\xi^\nu\Theta_{\mu\nu}$ with constant $\xi$, and $p,k$ are the symbols of the
contacts note. (b) says that $W_0[j]+W_1[h;j]$ is invariant under local supersymmetry and under
diffeomorphisms, at $h=0$ and to all orders in $j$.

## 2. The tensor away from the other labels

Define $W^q(A_K)$ by (12N), and in the same way
$W_1^q(\Theta A_K)(\Psi)=a_q^{-\sigma_K}W_1(\Theta A_K)(\Psi(\cdot/a_q))$. Here $\Psi$ is a
function of the position $y_0$ of $\Theta$ and of the positions of $A_K$ with values in symmetric
tensors.

**Lemma 2.** *Let $K\neq\varnothing$ and $r\le1$, and let $\Psi$ have support in a fixed ball
where $|y_0-y_i|\ge r$ for all $i\in K$. The $y_i$ can coincide with each other. There are linear
maps $\Psi\mapsto Q_1,Q_2$ with $\|Q_i\|_{C^M}\le Cr^{-C}\|\Psi\|_{C^{M'}}$, whose values vanish
near the total diagonals, such that*
$$
            W_1^q(\Theta A_K)(\Psi)=W^q(\bar J\,J\,A_K)(Q_1)+W^q(R\,A_K)(Q_2) .                                  \tag{4}
$$
*(4) holds with the same maps for the functionals $W^m_0,W^m_1$ of (7N), for both free forms with
masses.*

*Proof.* Let $\phi(x,y_0)=1$ for $|x-y_0|\le\frac r4$ and $\phi=0$ for $|x-y_0|\ge\frac r2$.
Insert the divergence of $\bar J_{\dot\alpha}$ at $x$ in the product of $J_{\nu\alpha}$ at $y_0$
and $A_K$, with the test function $\phi(x,y_0)\,\Psi^{\dot\alpha;\nu\alpha}(y_0,y)$, and take
connected values. On the support of $\phi\Psi$ the position $x$ is away from all $y_i$. So the
only contact is that with $J_{\nu\alpha}$. The numbers are on the total diagonal and do not
contribute. By the first line of (3) of the contacts note
$$
   W^q(\bar J_{\mu\dot\alpha}J_{\nu\alpha}A_K)\big(\partial^x_\mu\phi\;\Psi^{\dot\alpha;\nu\alpha}\big)
    =\pm a\,W_1^q(\Theta_{\nu\rho}A_K)\big(t^\rho_{\alpha\dot\alpha}\Psi^{\dot\alpha;\nu\alpha}\big)
     \pm a\,W^q\big(E^+_{\nu\rho;\kappa}(R)\,A_K\big)\big(t^\rho_{\alpha\dot\alpha}\,\partial^{y_0}_\kappa\Psi^{\dot\alpha;\nu\alpha}\big) .          \tag{5}
$$
The term with $p$ in that contact is zero, since $\partial^x\phi=0$ at $x=y_0$. The derivative $P$
acts on the function of $y_0$ that is left, and $\phi=1$ there. The equation is homogeneous in the
weight, so it holds at each scale with the same coefficients. The matrices satisfy
$\sum_{\alpha\dot\alpha}t^\rho_{\alpha\dot\alpha}\tilde t^{\,\sigma\,\dot\alpha\alpha}=2\delta_{\rho\sigma}$
for suitable $\tilde t$. So
$\Psi^{\dot\alpha;\nu\alpha}=\frac12\sum_\sigma\Psi^{\nu\sigma}\tilde t^{\,\sigma\,\dot\alpha\alpha}$
gives $W_1^q(\Theta A_K)(\Psi)$ on the right side of (5). On the left side
$\frac r4\le|x-y_0|\le\frac r2$, and in the last term $|y_0-y_i|\ge r$. So both functions vanish
near the total diagonals. For the free forms with masses (5) is Lemma 3 of the numbers note on
this test function. This holds for each $I_\chi$ with (6N), so for the one of Lemma 3 below too.
The new term there contains $h$. So $W_0^m$, $W^V$ and Theorem 2 of the numbers note do not
change. $\square$

A function that vanishes near the total diagonal is in the space $\mathcal Q$ of (13N). So we can
use Theorem 2 of the numbers note on the right side of (4). Let $W_1^V(\Theta A_K)(\Psi)$ be the
right side of (4) with $W^V$ in place of $W^q$. By Lemma 4 of the numbers note it is the limit for
$m\to0$ of the second free form, with $I_V$, minus the first one.

**Corollary 1.** *For $K$ and $\Psi$ as in Lemma 2, with some $C,M$ and a fast sequence $E_q$,*
$$
     \boxed{\ \big|W_1^q(\Theta A_K)(\Psi)-3\,W_1^V(\Theta A_K)(\Psi)\big|\le E_q\,r^{-C}\,\|\Psi\|_{C^M}\ } .                   \tag{6}
$$

The numbers note expected that products with $\Theta$ need another estimate, because $\Theta$ has
no spare dimension. This concerns the case where $\Theta$ meets another label. In (6) the other
labels may coincide, but $\Theta$ is separate.

## 3. The numbers of weight four

**Free multiplets.** The vector field acts on the free multiplets of §2 of the numbers note too.

**Lemma 3.** *In Lemma 2 of the numbers note one can choose $I_\chi$ such that in addition there
are linear transformations $\delta_\xi$ of the fields of each multiplet and $\delta'_\xi$ from the
vector to the chiral multiplet, with coefficients that can depend on $j$, such that*
$$
\begin{gathered}
 (\mathcal T_\xi+\delta_\xi)I=0\quad\text{for }I=I_V,I_\chi,M,\bar M,\\
 (\mathcal T_\xi+\delta_\xi)I'+\delta'_\xi I_\chi=0,\qquad(\mathcal T_\xi+\delta_\xi)I''+\delta'_\xi I'=0,\qquad \delta'_\xi I_V=\delta'_\xi I''=0 ,
\end{gathered}                                                                                    \tag{7}
$$
*where $\mathcal T_\xi I=I[\mathcal T_\xi j]|_{h=0}+\partial_hI[\operatorname{sym}\partial\xi]$.
For all $j$ the map $\delta_\xi+m\delta'_\xi$ is zero on the gauge directions
$(-\partial\omega,m\omega,-m\omega)$. Hence, for both free forms with masses,*
$$
         W_0^m[\mathcal T_\xi j]+W_1^m[\operatorname{sym}\partial\xi;j]=0                                                    \tag{8}
$$
*exactly.*

*Proof.* (7) and the statement on the gauge directions are finite sets of linear equations for
coefficients. [The checker](check_overlap_joint_ward_dec26.py) contains rational solutions and
tests all of them exactly, together with (6N) and (a) of Lemma 2 of the numbers note for the new
$I_\chi$. $\delta_\xi$ is the Lie derivative of densities, with the rotation of the spinor
indices. The coefficient of $\partial\!\cdot\!\xi$ relative to $\xi\!\cdot\!\partial$ is $\frac12$
for $D$, $\frac34$ for $\lambda,\bar\lambda$, $\frac14$ for $c,\bar c$ and zero for the other
fields. On $A$ it is combined with a gauge transformation, so
$\delta_\xi A_\mu=\xi^\nu f_{\nu\mu}$ up to a factor. On $F$ and $G$ there is one more term,
$\partial\xi$ times a source $\psi$ or $\bar\psi$ and $c$ or $\bar c$. (6N) does not see the
coefficient of a certain term of $I_\chi$ with $h$, two $\psi$, two $\bar\psi$ and the square of
$p+q$, because this term vanishes for $h=\theta_\varepsilon(j)$. (7) fixes it, with another value
than in the program of the numbers note.

(8) is proved like Lemma 3 of the numbers note. (8N) holds with $\mathcal T_\xi$ in place of
$\mathcal S$ and the matrix $\mathbf M$ of $\delta_\xi$ or $\delta_\xi+m\delta'_\xi$, since the
gauge condition $\mathbf G$ does not contain $j$ or $h$. For the labels $A_K$ and $\xi$ put
$D=5-\sigma_K$, the number of derivatives in weight four. The integrands have the degree
$1-\sigma_K=D-4$ in $(k,l,m)$. $\mathcal T_\xi$ preserves the weight and does not contain $m$, so
it commutes with the Taylor subtraction. A diagonal entry of $\mathbf M$ maps a field to itself.
So $\operatorname{STr}\mathbf M$ is a polynomial of degree $1-\sigma_K$ in $(k,l,m)$, or zero if
this is negative. This is at most $D$, so $1-\tau$ removes it. The shifts of $k$ are treated by
(9N) with this $D$. $\square$

**Linear forms.** Let $\mathcal A_4$, $\mathcal B_4$ and $\mathcal U_4$ be the spaces of all local
functionals of weight four that are linear in $\varepsilon$, linear in $\xi$, and of pairs $u$.
Here terms of $u$ with one source are admitted. As in (22N) a linear form on
$\mathcal A_4\oplus\mathcal B_4$ is given by homogeneous polynomials $P_K$ of degree
$\frac92-\sigma_K$ and $P'_K$ of degree $5-\sigma_K$ in the differences of the position $y_0$ of
$\varepsilon$ or $\xi$ and the positions $y_i$ of $A_K$, with values in tensors. They are zero if
this degree is not an integer or is negative, and they have the symmetry of equal labels. For
functions $\Gamma,\Gamma'$ that are symmetric in the $y_i$ and equal to $g(z)$ on the total
diagonal
$$
   \langle a,P\,\Gamma\rangle+\langle b,P'\,\Gamma'\rangle=\ell(a,b)\int g .                                              \tag{9}
$$
If $a$ and $b$ have a weight below four, the left side is zero.

*The functions.* Let $g\in C_c^\infty(\mathbb R^4)$. For $n\ge1$ let
$g_n\in C_c^\infty((\mathbb R^4)^n)$ be symmetric with $g_n(z,\dots,z)=g(z)$, and let
$f\in C_c^\infty(\mathbb R^4)$ be one near the projections of the supports of all $g_n$ that
occur. Put $\Gamma'_n(y_0;y)=f(y_0)\,g_n(y)$. Let $c\in C_c^\infty(\mathbb R^4)$ with $c(0)=1$.
For $n\ge2$ put
$$
  \Gamma_n(y_0;y)=\sum_{\varnothing\ne A\subset\{1..n\}}(-1)^{|A|+1}\,f(y_0)\,
      g_{n-1}\big(\underbrace{y_0,\dots,y_0}_{|A|-1},\,y_{A^c}\big)\prod_{i\in A}c(y_i-y_0),                                 \tag{10}
$$
and let $\Gamma_1$ be any function with $\Gamma_1(z;z)=g(z)$. Then
$$
       \Gamma_n(y_0;y)\big|_{y_i=y_0}=f(y_0)\,g_{n-1}(y_{\{i\}^c})\qquad(n\ge2,\ i=1..n) .                              \tag{11}
$$
Indeed let $i\in A$ and compare the terms of $A$ and $A\setminus\{i\}$ in (10) for $A\neq\{i\}$.
At $y_i=y_0$ they have the same functions and opposite signs. The term with $A=\{i\}$ is left. In
particular $\Gamma_n(z;z,\dots,z)=g(z)$.

**Lemma 4.** *Let $\ell(\mathcal Su,\mathcal Tu)=0$ for all $u\in\mathcal U_4$. Put
$\Phi=(P_K\Gamma_{|K|})_K$ and $\Phi'=(P'_K\Gamma'_{|K|})_K$ for $K\ne\varnothing$. Then the
pairing of the left sides of (1) with $\Phi$ and $\Phi'$ is*
$$
   \sum_{K}W_0(A_{K})(Q_{K})+\sum_{K}W_1(\Theta A_{K})(\Psi_{K}),\qquad
   Q_K\in\mathcal Q_K,\qquad \Psi_K=-\operatorname{sym}\big(P'_K\otimes\partial f\big)(y_0)\;g_{|K|}(y) .                                 \tag{12}
$$
*On the support of $\Psi_K$ the point $y_0$ is at a positive distance from all $y_i$.*

*Proof.* *The part with $W_1$.* By (1) it is the pairing of $W_1(\Theta A_{K'})$ with
$\theta^\top\Phi-\operatorname{sym}\partial^{y_0}\Phi'$. The first term is the sum of the
restrictions of $\Phi_K$ to $y_0=y_i$, where $K=K'\cup\{i\}$ with a current $i$, contracted with
the tensors in (3N). Take $u=(0,u_1)$, where $u_1$ has the labels $\Theta$ and $A_{K'}$ with
$K'\ne\varnothing$. As in the proof of Lemma 10 of the numbers note the assumption gives
$$
         \theta^\top P-\operatorname{sym}\partial^{y_0}P'=0                                                                  \tag{13}
$$
for each $K'$, as polynomials of degree $4-\sigma_{K'}$. By (11) each restriction of
$\Gamma_{|K'|+1}$ is $f(y_0)\,g_{|K'|}(y)$, for all $i$ and both currents. This is
$\Gamma'_{|K'|}$. So $\theta^\top\Phi-\operatorname{sym}\partial^{y_0}\Phi'$ is $f\,g_{|K'|}$
times (13), minus the term in which the derivative acts on $f$. This is $\Psi_{K'}$. For
$K'=\varnothing$ the value $W_1(\Theta)$ is zero, because $\Theta$ has mean zero in $T$. This is
before the change of Lemma 1. The function
$\partial f$ vanishes near the positions that occur in $g_{|K'|}$.

*The part with $W_0$.* $Q=S^\top\Phi+\mathcal T^\top\Phi'$. Take $u=(u_0,0)$. The assumption gives
that the homogeneous polynomial $(S^\top P+\mathcal T^\top P')_{K'}$ of degree $4-\sigma_{K'}$ is
zero. In $Q_{K'}$ the terms where a derivative acts on some $\Gamma$ or $\Gamma'$ contain
polynomials of degree at least $5-\sigma_{K'}$. The others contain restrictions of $\Gamma_n$ or
$\Gamma'_n$, each of which is $g(z)$ plus a function that vanishes on the total diagonal. For the
part $\psi\to\partial\varepsilon$ of $S$ this is $\Gamma_n$ itself, with $y_0$ as one of the
positions. So
$Q_{K'}$ vanishes on it to the order $4-\sigma_{K'}$. $\square$

**Proposition 1.** *For any $e$ there is a covariant $u\in\mathcal U_4$ with $a_4=\mathcal Su$ and
$b_4=\mathcal Tu$.*

*Proof.* Let $\ell$ be as in Lemma 4. Pair (1) with
$P_K\,\Gamma_{|K|}(\cdot/a_q)=a_q^{\frac92-\sigma_K}\Phi_K(\cdot/a_q)$ and
$P'_K\,\Gamma'_{|K|}(\cdot/a_q)=a_q^{5-\sigma_K}\Phi'_K(\cdot/a_q)$. By (9) the right side is
$a_q^4\,\ell(a_4,b_4)\int g$. All operators preserve the weight. So by (12), for every $q$,
$$
     \ell(a_4,b_4)\int g=\sum_KW^q(A_K)(Q_K)+\sum_KW_1^q(\Theta A_K)(\Psi_K) .                                                \tag{14}
$$
Sets $K$ with one label give zero in the first sum. Let $q\to\infty$. By Theorem 2 of the numbers
note and Corollary 1 the right side tends to three times the same expression with $W^V$ and
$W^V_1$. This is zero: pair Lemma 3 of the numbers note and (8) with $\Phi$ and $\Phi'$, for both
free forms. By (12) the result is the sum in (14) for $W_0^m$ and $W_1^m$. By (4) it contains only
values of $W_0^m$ on the spaces $\mathcal Q$, so it has a limit for $m\to0$ by Lemma 4 of the
numbers note. The difference of the two forms gives $W^V$. So $\ell(a_4,b_4)=0$ for each $\ell$
that vanishes on the pairs $(\mathcal Su,\mathcal Tu)$. Hence $(a_4,b_4)$ is such a pair. Take the
mean of $u$ over the finite group of the proper signed permutations and the charge. A term of $u$
with one source, or with $h$ alone, is a total derivative. $\square$

**Proof of Theorem 1 (a).** Renormalize by $-u$ and use Lemma 1. The parts have different weights
and do not interfere. $\square$

## 4. The numbers of weight two

In this section $e=0$. So $a_0=0$. By Lemma 11 of the numbers note we can assume that $W_0$ and
$W_1$ are invariant under $\operatorname{Spin}(4)$ and that $b_2=0$. The consistency condition
(27N) of two supersymmetries then reads in weight two
$$
   \Big(S_{\varepsilon_1}a_{\varepsilon_2}+a^1_{\varepsilon_2}[\theta_{\varepsilon_1}(j);j]\Big)
     -\Big(S_{\varepsilon_2}a_{\varepsilon_1}+a^1_{\varepsilon_1}[\theta_{\varepsilon_2}(j);j]\Big)=a_\eta[j] .                         \tag{15}
$$
Here $a^1_\varepsilon[h;j]$ are the numbers in the identity of the supercurrents at first order in
$h$. By Lemma 12 of the numbers note (15) gives $a_2=\mathcal Su$, but not that $\mathcal Tu=0$.
So a second condition is needed.

**Two tensors.** For the divergence of $\Theta_\xi$ beside a second tensor $\Theta(h)$ Theorem 1
of the note on coinciding points admits no further label. We need the following cases.

**Lemma 5.** *Let $A_K$ be one current, or one $J(\psi)$ and one $J(\bar\psi)$. Then*
$$
   T\big(k\!\cdot\!\Theta_\xi\;\Theta(h)\,A_K\big)=\sum_{I\neq\varnothing}T\big(C_\xi(k;O_I)\,O_{I^c}\big)+\text{numbers},\qquad O=(\Theta(h),A_K),       \tag{16}
$$
*where $C_\xi(k;O_I)$ is a local field at one point, with $w'+n\le5-\sigma_I$ for a field of
dimension $w'$ and $n$ symbols. For $|I|\ge2$ it vanishes at $k=0$. If $A_K=J(\psi)J(\bar\psi)$,
the number for the full set is a local functional $b^1_\xi[h;\psi,\bar\psi]$ of weight at most
four.*

*Proof.* Follow the proof of Theorem 1 of the note on coinciding points. The labels are now
$\Theta_\nu$, $\Theta(h)$ and one or two currents. Its Lemma 2 admits two labels of dimension
four. For a scheme (4) there the powers are the same, as in the proof of Theorem 2 (b) of the
contacts note. The new blocks are $\{\Theta,A\}$ and $\{\Theta,A,B\}$ with a field of dimension
$w'=4-\sigma$ of the block, and $\{\Theta,\Theta\}$ with a field of dimension four, or with a
bilinear and one derivative. In all of them the power is the one of the block. So only the
exponents (11) there have to be checked. They are
$$
                     e_n=\sigma_K+n-1                                                                               \tag{17}
$$
for the terms of order $n$ of the expansion of the test function at the total diagonal.

*One current.* $e_n=n-\frac12$. So the term $n=0$ needs an argument, as in the exceptional cases
there. It is enough to show that for $\Phi=f(x)\,\Psi$, with $f=1$ near the projections of the
support of $\Psi$, all of the right side of (16) is given by the terms with one label. The left
side is the flux of $\Theta_\nu$ around $E=T(\Theta(h)A)(\Psi)$, and those terms give
$\partial_\nu E$. So we have to show that the flux is $\partial_\nu E$. In all words, up to an
error $\epsilon$, $E$ is a sum of products $\Theta(h_i)\,A(g_i)$ with separated supports and of
one field $O(v;g)$ with $v\in V_{7/2}$, and $\partial_\nu E$ is the same expression with the
derivatives of the profiles. Composites in the word are replaced by fields first. This is the
claim in the proof of Theorem 4 of the note on coinciding points: by its Lemma 2 the part
$\eta_q\Psi$ gives fields of $V_{7/2}$ with $n$ derivatives of size $a_q^{\frac12+n-\frac12}$ up
to $p_qL^{q/4}$, so only $n=0$ is left, with an error $a_q^{1/2}L^{-q/20}$. On the products the
flux is $\partial_\nu$ by (17) and (32) of the algebra note: the flux of $\Theta_\nu$ is that of
$\frac1a\{\mathsf q,\bar{\mathsf q}\}$, since an improvement has no flux. On $O(v;g)$ it is
$\partial_\nu$ as well, also if $v$ is not in the multiplet of the current: by (19) of the
generation note
$$
  \omega_\infty\big(\Theta_\nu(\partial f)\,O(v;g)\,W\big)=\lim_q\omega_\infty\big(\Theta_\nu(\partial f)\,E_q(v;g)\,W\big)
     =\lim_q\omega_\infty\big(E_q(v;-\partial_\nu g)\,W\big)=\omega_\infty\big((\partial_\nu O)(v;g)\,W\big),                                    \tag{18}
$$
because $E_q(v;g)$ is a sum of currents of the multiplet and of products of currents and bilinears
at different points, and it commutes with translations. Now split a general test function into
$f(x)\,\Phi(y_1;y_1,y_2)$ and a function that vanishes at $x=y_1$. The expansion of the second one
starts with $n=1$, where $e_1=\frac12$. The rest of the proof is unchanged. A number does not
occur, since the labels have odd parity.

*Two currents.* $e_n=n\ge0$. So there is no exception for the full set. The identity for smaller
sets is used in the step on supports. For these sets it is Theorem 1 of the note on coinciding
points, or the case of one current. For the full set the numbers have the size
$p_qL^{q/8}a_q^{e_0}$ on a function at the scale $a_q$, and a term with $n$ derivatives gives
$a_q^{4-n}$. So $n\le4$, and the weight is $-1+0+1+n\le4$.

*$k=0$.* For $\Phi=f(x)\Psi$ the left side is the flux around $T(\Theta(h)A_K)(\Psi)$, which is
the translation. For one current this was shown. For two currents the approximation of the
composite is the same, with bilinears and fields of dimension four in place of $V_{7/2}$. Products
of $T(\Theta(h)J)$ and $\bar J$ at different points occur too. For the first factor use the case of
one current, with (18) for the fields of $V_{7/2}$ in it. For
$\sigma=1$ the components with $w'=4$ tend to zero, and all bilinears are in the multiplet. The
terms with one label give the translation. So the others vanish at $k=0$ in all words. We choose
them to vanish at $k=0$ identically. This can change them by a null field, for example the
divergence of a current, and then only the contacts of larger sets change. $\square$

*Scheme.* The lemma is stated for $T$. A change of $T$ by numbers, as in Lemma 11 of the numbers
note, does not change the contacts with a field. It changes $b^1$, and $a^1$ above, by local
functionals of weight at most four. So we can use Lemmas 5 and 6 after such a change.

**The second condition.** Let $\eta'$ be minus the parameter in (7) of the contacts note,
$$
         \eta'=-(\xi\!\cdot\!\partial)\varepsilon+\tfrac12\,\partial_\mu\xi_\nu\,\varepsilon\mathsf S_{\mu\nu} .                                  \tag{19}
$$

**Lemma 6.** *Let $K$ be a set of labels without $\bar J$, or one $J$ and two $\bar J$. Then the
terms of (20) with the sources of $K$ satisfy, for $\varepsilon$,*
$$
    a_\varepsilon[\mathcal T_\xi j]+a^1_\varepsilon[\operatorname{sym}\partial\xi;j]-b_\xi[S_\varepsilon j]-b^1_\xi[\theta_\varepsilon(j);j]=a_{\eta'}[j] .    \tag{20}
$$
*The same holds for $\bar\varepsilon$ and the mirror images of these sets. For a set $K$ of the
first kind the term with $b^1$ is absent.*

*Proof.* Evaluate $T(p\!\cdot\!J_\varepsilon\;k\!\cdot\!\Theta_\xi\;A_K)$ twice, first for the
divergence of $J_\varepsilon$ and then for that of $\Theta_\xi$, and in the other order.

*All steps are covered.* If $\Theta_\xi$ is taken first, then only currents, bilinears and the
contact $C_\xi(k;p\!\cdot\!J_\varepsilon)$ occur, by (S3) of the contacts note. After this there
is no $\Theta$. If $J_\varepsilon$ is taken first, then $\Theta$ arises as
$C_\varepsilon(p;J(\bar\psi))$ beside $k\!\cdot\!\Theta_\xi$, for each $\bar J$ in $K$. The labels
beside these two are none for the first kind of sets, because there is no $\bar J$, and one $J$
and one $\bar J$ for the second kind. This is (16). Contacts with two or three labels of $K$
contain no $\Theta$. In the contacts of $J_\varepsilon$ with $k\!\cdot\!\Theta_\xi$ and labels of
$K$ at most one $\Theta$ is left. By (7) of the contacts note the difference of the two orders at
$K=\varnothing$ is $(p+k)\!\cdot\!J_{-\eta'}$, and its divergence is evaluated by (3N).

*Fields.* The difference of the two evaluations is $\sum_{I\subset K}T(F_I\,A_{K\setminus I})$
plus numbers. $F_I$ is a local field that vanishes in all words, by induction. We claim that $F_I$
is **identically** zero as a combination of labels and symbols, for each $I\neq K$. Then
$T(F_I\,A_{K\setminus I})=0$ also if the other labels are at the same point. First let $p=k=0$.
Then $C_\xi$ is $-(\xi\!\cdot\!P)$ on each label and zero on two or more, by (S3) and Lemma 5. The
contacts of $J_\varepsilon$ do not depend on the position, so they commute with it. The contacts
with $\eta'$ and with $\Theta(k\xi)$ vanish. In (8) of the contacts note the field is taken as
the combination of $\Theta$ and derivatives of the bilinears of the multiplet that is written there.
So all terms cancel, and each term that is left in
$F_I$ has a factor $p$ or $k$. For a field of dimension $w'$ with $n\ge1$ symbols
$w'+n\le\frac{11}2-\sigma_I$, by (10) of the note on coinciding points for both steps. Use the
symbols $p,k,P$ and those of all labels of $I$ but one. They are independent. If $w'$ is $3$ or
$\frac72$, then the coefficients vanish as vectors, because there are no null fields. If $w'=4$,
then $I$ is one current and $n=1$. The coefficient of $p$ or of $k$ is a class in
$\mathcal V/\mathcal N$. By (3), (8) and (9) of the contacts note it is a combination of
$\Theta_{\mu\nu}$, $\partial_\lambda R_\tau$, $\partial_\lambda\chi$ and
$\partial_\lambda\bar\chi$. These are linearly independent, by the proof of (26N). So their
coefficients vanish.

*Numbers.* A number for a part of the labels multiplies the product of the others and drops out of
connected values. So the connected values with all labels of $K$ at one point give (20): the four
terms on the left are the numbers in the two steps of the two orders, and the right side is the
number in the divergence of $J_{\eta'}$. $\square$

The terms of (20) have a definite weight. So (20) holds for the parts of weight two. All operators
are covariant under $\operatorname{Spin}(4)$, and $a$ and $b$ are invariant. So we can replace
$a^1$ and $b^1$ by their means over $\operatorname{Spin}(4)$.

**Lemma 7.** *Let $a_\varepsilon[j]$, $a^1_\varepsilon[h;j]$ and $b^1_\xi[h;\psi,\bar\psi]$ be
local functionals of weight two and of charge zero modulo four that are invariant under
$\operatorname{Spin}(4)$. Let (15) hold, and (20) with $b_\xi=0$ for the sets $K$ of Lemma 6. Then
$a=\mathcal Su$ for a pair $u$ of weight two with $\mathcal Tu=0$.*

*Proof.* The charge is $0$ or $\pm4$, as in Lemma 12 of the numbers note. Write the conditions at
finitely many sources as $Aa+Bc=0$, where $c$ contains the coefficients of $a^1$ and $b^1$. Let
$N$ be a basis of the kernel of $u\mapsto\mathcal Tu$, and $\mathcal R=\mathcal SN$. The
projection of the solutions to $a$ has the dimension
$\dim a-\operatorname{rank}(A\,|\,B)+\operatorname{rank}B$. The elements of the image of
$\mathcal R$ in it have the dimension
$\operatorname{rank}\mathcal R-\operatorname{rank}(A\mathcal R\,|\,B)+\operatorname{rank}B$. So
the projection is contained in the image of $\mathcal R$ if
$$
    \dim a-\operatorname{rank}(A\,|\,B)\ \le\ \operatorname{rank}\mathcal R-\operatorname{rank}(A\mathcal R\,|\,B) .                                              \tag{21}
$$
The sources are plane waves with integer momenta and polarizations and with nilpotent marks. So
all matrices have integer entries. A rank modulo a prime is a lower bound for the rank. This is
used for $(A\,|\,B)$ and $\mathcal R$. An integer matrix of independent columns that
$(A\mathcal R\,|\,B)$ maps to zero gives an upper bound for its rank. The checker verifies this in
integers. The numbers are

| charge | $\dim a$ | $\dim a^1$ | $\dim b^1$ | $\dim u$ | $\dim\ker\mathcal T$ | $\operatorname{rank}\mathcal R$ | $\operatorname{rank}(A\vert B)\ge$ | $\operatorname{rank}(A\mathcal R\vert B)\le$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $0$ | 174 | 886 | 492 | 103 | 22 | 21 | 1310 | 1157 |
| $\pm4$ | 40 | 169 | 0 | 15 | 5 | 5 | 179 | 144 |

Both sides of (21) are $-1136$ for charge zero and $-139$ for charge $\pm4$. $\square$

All elements of the image of $\mathcal R$ solve the conditions, as they must. The checker verifies
this as well. So for charge zero there are exactly $21$ solutions. With (15) alone there are $26$,
by ranks modulo a prime. This is in the checker too. A separate run gave $26$ also with (15) and
the sets without $\bar J$. So the sets of one $J$ and two $\bar J$, and their mirror images, are
needed. The proof does not use the number $26$.

**Proof of Theorem 1 (b).** Apply Lemma 11 of the numbers note. By Lemmas 6 and 7
$a_2=\mathcal Su$ with $\mathcal Tu=0$ and $u$ invariant under $\operatorname{Spin}(4)$. The
renormalization $-u$ removes $a_2$ and leaves $b_2=0$. Then take $u$ of weight four from
Proposition 1. $a_4$ and $b_4$ are invariant and $\mathcal S,\mathcal T$ are covariant, so we can
take the mean of $u$ over $\operatorname{Spin}(4)$. The renormalization $-u$ removes $a_4$ and
$b_4$. By Lemma 1 there is nothing in weight zero, because $e=0$. So $a_\varepsilon[j]=0$ and
$b_\xi[j]=0$. In a word with $W$ the numbers multiply the values of the remaining labels, so they
are absent there too. This is (3).

(c) This is the common kernel of $\mathcal S$ and $\mathcal T$ in weight two. The checker finds it
exactly, in integers. It has dimension one for charge zero and zero for charge $\pm4$. Its
projection to $u_0$ is not zero, with the terms $\psi\,\partial\bar\psi$, $V^2$, $s\bar s$,
$V\psi\bar\psi$, $s\psi\psi$, $\bar s\bar\psi\bar\psi$ and $\psi\psi\bar\psi\bar\psi$. $\square$

The matrices do not depend on the coupling. So the freedom in (c) is one number for each
$\omega_\infty$. One can use it, for example, to prescribe the value of
$\sum_\mu T^\bullet(R_\mu R_\mu)(\Phi)$ for one function with $\int\Phi(y,y)\,dy\ne0$. The terms of
weight two in all other products are then fixed. The functional $u$ is invariant in the orders zero
and one in $h$, which are the only ones considered here. Its terms are those of the action of
supergravity, where the number is the inverse of Newton's constant. This remark is only
descriptive.

**Corollary 2.** *Let $e=0$ and let $E=T^\bullet(A_1\cdots A_n)(\Phi)$ with currents and
bilinears, and any coincidences. Let $\mathsf X$ be one of the fluxes
$\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha},\partial_\nu$ and $\mathsf M_{\rho\sigma}$ around
$E$. They are given by (3) for $\varepsilon$ and $\xi$ that are constant or a rotation near the
support of $\Phi$, without numbers, and $\omega_\infty(\mathsf XE)=0$.*

*Proof.* The formula is (3). For $\mathsf q$ and $\bar{\mathsf q}$ the last statement is Corollary
1 of the numbers note. It uses $e=0$ through Theorem 2 of the cone note. The proof holds in each
scheme by numbers for which (1) holds with $a_\varepsilon=0$, since products in two such schemes
differ by products with fewer labels and numbers. For $\Theta$ it
is the second line of (1) with $b=0$ and the invariance of $W_0$ under translations and rotations.
$\square$

## 5. What this gives and what it does not

In the first three points let $e=0$, except where every $e$ is mentioned.

* **E14.2.** The identity of $\Theta$ holds with exact contacts at all coincidences of currents
  and bilinears, and no number is left. For every $e$ the mean value of $\Theta$ is normalized by
  the algebra: it is $-e\,\delta_{\mu\nu}$, and with it no number is left in $\bar{\mathsf q}J$
  and $\mathsf q\bar J$. This fixes the additive constant.
* **E13.2, E12.2.** The identities of $J$ and $\bar J$ hold in the same scheme.
* **E15.2, E16.2.** One renormalized functional of the sources satisfies both identities in (1).
  The commutators of local supersymmetries and diffeomorphisms are consistent on it. Among the
  schemes that differ from it by numbers and are invariant under $\operatorname{Spin}(4)$ it is
  unique in weight two up to one number.
* For every $e$ the numbers of weight four are a trivial cocycle for $J,\bar J$ and $\Theta$
  together.

It does not give the following.

* The numbers in the identity of $J$, $\bar J$ or $\Theta$ beside a further $\Theta$, that is
  $a^1$ and $b^1$. They enter (15) and (20) only as unknowns. In general, products with two or
  more $\Theta$, products with $F,\bar F$, and labels outside the multiplet.
* Theorem 1 (b) without the hypothesis $e=0$. The vacuum energy note gives it for almost every
  coupling in an interval and a suitable sequence of periods. For $e>0$ the numbers of weight two
  are left.
* The freedom in weight four. Its dimension is not computed.
* Cutoffs on all pairs at once, and a comparison with the original marked lattice functional.
  Uniqueness of the limit $\omega_\infty$.
* An operator statement. The fluxes are local.

## 6. Finite check

    python3 -I -B -W error check_overlap_joint_ward_dec26.py

The [checker](check_overlap_joint_ward_dec26.py) works with integers only, except for the
comparison with the tables of the contacts note, which has small integers in floating point
numbers. It tests

* the tables of $\mathcal T_\xi$ and of (19) against the program of the contacts note, on all labels;
* (6N) and (7), the statements on the gauge directions, and the invariance of the actions at first
  order in $h$, for all sets of sources up to the weights that occur;
* the dimensions, the ranks and the integer null spaces in Lemma 7, that all changes in the image
  of $\mathcal R$ solve the conditions, the number of solutions of (15) alone modulo a prime, and
  the kernel in Theorem 1 (c).

An identity between invariant functionals is tested on enough samples: the number of independent
functionals is counted with characters, and the rank of the samples modulo a prime reaches this
number. It does not test an estimate of the packets, a limit, a loop integral, (8), Lemma 4, Lemma
5 or Lemma 6.

The program counts 592 checks. The bounds that exclude an overflow of 64 bits are not counted. It
needs numpy, about two gigabytes, and runs for one or two minutes in four processes.

In a mutation test 67 single changes of the tables in the program were all detected. The program
for Lemma 7 was not mutated in this way.

## 7. Review

Two agents of the same model family read the draft, one §§1–3 and one §§4–6 with the program. This
is not a reading by another model family.

* *§§1–3.* The reader confirmed Lemmas 1–4, Corollary 1, Proposition 1, Theorem 1 (a) and Corollary
  2. A program of the reader tests (10) and (11). It found no false statement of a lemma. It found
  that Lemma 3 called $\delta_\xi$ the Lie derivative without the weights and did not say that it
  depends on the sources, that the uniqueness in §5 was stated without its hypotheses, and that the
  condition of two sources in each term was missing. Several steps were too short.
* *§§4–6.* The reader confirmed Lemmas 5–7 and Theorem 1 (b), (c), and derived (19) and the signs in
  (20) again, by hand and with a program of its own: with the opposite sign of $\eta'$ the condition
  fails. It found a wrong reference in the proof of Lemma 5, a remark on the coefficient of a
  $\delta$ function that has no meaning for a renormalized product, a number that the program did
  not compute, and a count of the checks that consisted mostly of bounds against overflow.

All of this is corrected. The corrections were not read again. The readers did not check the
sources, the inputs of the packets, or the ranks in Lemma 7 with a second program. A reading by
another model family is needed, above all of Lemmas 2, 4, 5 and 6.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
