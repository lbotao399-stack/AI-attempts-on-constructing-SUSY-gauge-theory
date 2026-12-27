# The numbers in the Ward identities of several supercurrents

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, E12.2, E15.2 and E16.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **c26ffd1ab7b04d2df1a0c359c62a289902d50b93**. Use
[the contacts note](overlap_current_contacts_dec26.md),
blob **45912f1080e1fef6680f00a638a5fa509117777d**,
[the note on coinciding points](overlap_coinciding_ward_dec25.md),
blob **f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**,
[the short-distance note](overlap_short_distance_dec25.md),
blob **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**,
[the algebra note](overlap_supercharge_algebra_dec25.md),
blob **5d6e73239bb2937d3225e85794f27910c7446791**,
[the rotation note](overlap_rotations_dec26.md),
blob **85f13a2f3805d247d5966581607b14f31523f1a6**,
[the cone note](overlap_forward_cone_dec26.md),
blob **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**,
[the note on translations](overlap_antiperiodic_states_dec25.md),
blob **29703740ecaae04097e2ee4d223ae7b8436f0ae7**, and
[the vacuum energy note](overlap_vacuum_energy_zero_dec26.md),
blob **d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**.

The contacts note determines all local terms with a field in the divergence of a supercurrent inside a
renormalized product of currents and bilinears. It leaves open the *numbers*: local terms without a field, where
all labels of a set sit at one point. They are the place where an anomaly could be left. We prove here
the following.

> **If the vacuum energy density is zero, there is a finite renormalization by numbers after which the Ward
> identities of $J$ and $\bar J$ hold for any number of currents and bilinears, at all coincidences, with no
> numbers at all.** For any vacuum energy density the numbers of the highest order can be removed.

* *Orders* (§1). By charge and inversion the numbers have weight four, two or zero. The number of weight zero is
  the vacuum energy density.
* *Weight four* (§§2–4). These numbers do not depend on the scale. We compute them at short distance, where the
  products of currents tend to those of free vector multiplets, **also at coinciding points** (Theorem 2). For free
  multiplets they are trivial, because the multiplets have masses that respect the same identities.
  The products with $\Theta$ are not needed for the limit. A choice of the test functions removes them.
* *Weight two* (§5). These numbers are not seen at short distance. They obey a consistency condition. By rotation
  invariance and the fluxes of $\Theta$ it can be brought to a form that has only trivial solutions. The last step
  is a finite computation of ranks.

In weight two one coefficient stays free that acts on currents and bilinears. It belongs to one invariant functional of the sources, with the terms of the action of supergravity.

The numbers in the divergence of $J$ beside $\Theta$, those of $\Theta$ itself, products with two $\Theta$, and
simultaneous cutoffs are not treated. The result is conditional on the packets cited and on their November inputs. For
almost every coupling in an interval the vacuum energy note gives the hypothesis. Spin is antiperiodic on all four
axes. No grade is changed here.

## 1. Setting and result

**Sources.** $T$ is the standard scheme of the contacts note. All labels have mean zero. For
smooth sources $j=(\psi^{\mu\alpha},\bar\psi^{\mu\dot\alpha},V^\lambda,s,\bar s)$ and a symmetric
$h^{\mu\nu}$ with compact support, $\psi,\bar\psi$ odd, let
$$
   Z[j;h]=\omega_\infty\Big(T\exp\big(J(\psi)+J(\bar\psi)+R(V)+\chi(s)+\bar\chi(\bar s)+\Theta(h)\big)\Big),\qquad
   \log Z=W_0[j]+W_1[h;j]+O(h^2) .                                                                \tag{1}
$$
These are formal power series in $j$, and $W_1$ is linear in $h$. The coefficients of $W_0$ are
the connected values $W(A_K)(\Phi)$ of $T(A_K)(\Phi)$ in $\omega_\infty$. Here $A_K$ is a set of
labels $J,\bar J,R,\chi,\bar\chi$ and $\Phi$ is a test function of their positions. They are zero
for one label. The *weight* of the source of a field of dimension $w$ is $\sigma=4-w$: it is
$\frac12$ for $\psi,\bar\psi$, one for $V,s,\bar s$, and zero for $h$. A derivative has weight
one, and $\sigma_K=\sum_{i\in K}\sigma_i$.

**The identity.** For odd functions $\varepsilon^\alpha,\bar\varepsilon^{\dot\alpha}$, written as
one $\varepsilon$ of weight $-\frac12$, insert the divergences of $J$ and $\bar J$ with
$\varepsilon$. By (11) of the contacts note, with the numbers restored, there is a derivation
$\mathcal S_\varepsilon$ on functionals of the sources with
$$
      \mathcal S_\varepsilon\log Z=a_\varepsilon[j;h],\qquad
      a_\varepsilon[j;h]=a_\varepsilon[j]+a^1_\varepsilon[h;j]+O(h^2) .                                      \tag{2}
$$
$\mathcal S_\varepsilon$ shifts $\psi,\bar\psi$ by $\partial\varepsilon,\partial\bar\varepsilon$,
and replaces the sources of the labels of each contact by the source of the field in it. The
labels are bilinears and currents, and at most one $\Theta$. This is the range of Theorem 1 of the
note on coinciding points. At $h=0$ all contacts are fixed tensors times powers of $a$, and in
(10) there equality holds for them. So $\mathcal S_\varepsilon$ preserves the weight at $h=0$. The
contacts with one $\Theta$ and two or more other labels exist by that theorem. We do not need them
explicitly. $a_\varepsilon$ is a *local functional*: the integral of a polynomial in
$\varepsilon,j,h$ and their derivatives, linear in $\varepsilon$. By (10) there with $w'=0$ its
weight is at most four. A block of numbers in (11) multiplies the product of the other labels. So
it is additive in $\log Z$.

At $h=0$ let $S_\varepsilon$ be the part of $\mathcal S_\varepsilon$ that acts on $j$, and
$\theta_\varepsilon(j)$ the source of $\Theta$ that it makes. By (3) of the contacts note
$$
    S_\varepsilon W_0+W_1[\theta_\varepsilon(j);j]=a_\varepsilon[j],\qquad
    \theta_\varepsilon(j)^{\nu\rho}=\mp a\,t^{(\rho}_{\alpha\dot\alpha}
         \big(\bar\varepsilon^{\dot\alpha}\psi^{\nu)\alpha}+\varepsilon^\alpha\bar\psi^{\nu)\dot\alpha}\big) .                    \tag{3}
$$
We need only that $\theta_\varepsilon(j)$ is bilinear in $\varepsilon$ and $\psi,\bar\psi$ at the
same point and contains no derivative.

**Lemma 1.** *$a_\varepsilon[j]=a_4+a_2+a_0$ with weights four, two and zero. $a_0$ is a multiple
of the numbers in (23) of the algebra note, so it is zero if and only if the vacuum energy density
$e=-m/a$ is zero.*

*Proof.* Let $n_\varepsilon,n_\psi,\dots$ be the numbers of factors and $k$ the number of
derivatives in a term. The total inversion is a proper signed permutation. It can be lifted such
that undotted indices change sign and dotted ones do not. So $n_\varepsilon+n_{\bar\psi}+n_V+k$ is
even. Here $\bar J_{\mu\dot\alpha}$ changes sign with its vector index only, and $J_{\mu\alpha}$
does not. The charge $n_{\bar\psi}-n_\psi+n_{\bar\varepsilon}-n_\varepsilon+2n_s-2n_{\bar s}$ is
zero modulo four. Twice the weight is
$-n_\varepsilon-n_{\bar\varepsilon}+n_\psi+n_{\bar\psi}+2(n_V+n_s+n_{\bar s}+k)$. By the first
statement it is minus the charge modulo four. So the weight is even. It is not negative, since a
term with $\varepsilon$ alone is a total derivative. Weight zero has one current and no
derivative. By (23b) there the numbers of both currents are equal. $\square$

**Renormalization by numbers.** Let $u=(u_0[j],u_1[h;j])$ be local functionals of weight at most
four, $u_1$ linear in $h$, covariant under proper signed permutations and charge, with at least
two sources in each term. The scheme (4) of the note on coinciding points with these numbers
replaces $\log Z$ by $\log Z+u_0+u_1+O(h^2)$. The condition on the weight is the one on the number
of derivatives there. No local term with a field changes. So (S1)–(S3) of the contacts note stay
true, and
$$
     a_\varepsilon\ \longmapsto\ a_\varepsilon+\mathcal S_\varepsilon u,\qquad
     \mathcal S_\varepsilon u:=S_\varepsilon u_0+u_1[\theta_\varepsilon(j);j] .                               \tag{4}
$$

**Theorem 1.** *Let $\omega_\infty$ be a four-space functional of the packets.*

*(a) There is a finite renormalization by numbers after which $a_\varepsilon$ has weight at most
two.*

*(b) Let $e=0$. There is a finite renormalization $T^\circ$ of $T$ by numbers such that for each
set $A_1,\dots,A_n$ of currents $J,\bar J$ and bilinears, each test function and each separated
word $W$*
$$
\boxed{\;T^\circ(p\!\cdot\!J_\varepsilon\,A_1\cdots A_n)=\sum_{\varnothing\ne I\subset\{1..n\}}T^\circ\big(C_\varepsilon(p;A_I)\,A_{I^c}\big)\;}       \tag{5}
$$
*with the contacts (3), (12), (13) and Theorem 1 (c) of the contacts note, and the same for
$\bar J_{\bar\varepsilon}$. There are no numbers. For the functionals of the sources this is
$S_\varepsilon W_0+W_1[\theta_\varepsilon(j);j]=0$.*

*(c) The changes $u$ of weight two that are invariant under $\operatorname{Spin}(4)$ and keep (5)
form a space whose projection to $u_0$ has dimension one. The functional $u_0$ in it contains the
terms $\psi\,\partial\bar\psi$, $V^2$, $s\bar s$, $V\psi\bar\psi$, $s\psi\psi$,
$\bar s\bar\psi\bar\psi$ and $\psi\psi\bar\psi\bar\psi$.*

## 2. Free multiplets with masses

**Actions.** Let $A_\mu,\lambda_\alpha,\bar\lambda_{\dot\alpha},D$ be the fields of a vector
multiplet, of dimensions $1,\frac32,\frac32,2$, and $f,\bar f$ the selfdual and the antiselfdual
part of the curl of $A$. Let $p,c_\alpha,F$ and $q,\bar c_{\dot\alpha},G$ be those of a chiral
multiplet and its conjugate, of dimensions $1,\frac32,2$. These are classical fields with one
color, and we do not ask for reality. We consider integrals of polynomials that are quadratic in
these fields, and polynomial in the sources and in derivatives, with rational coefficients up to
powers of $a$, of first order in $h$. For such an $I$ put
$\mathcal S_\varepsilon I=S_\varepsilon I|_{h=0}+\partial_hI[\theta_\varepsilon(j)]$.

**Lemma 2.** *There are such functionals $I_V$ and $I_\chi$ of weight four, $M,\bar M,I'$ of
weight three and $I''$ of weight two, a linear transformation $\delta_\varepsilon$ of the fields
of each multiplet, and one $\delta'_\varepsilon$ from the vector to the chiral multiplet, all
depending on $j$, with*
$$
\begin{gathered}
 (\mathcal S+\delta)I_V=0,\qquad(\mathcal S+\delta)I_\chi=0,\qquad(\mathcal S+\delta)M=(\mathcal S+\delta)\bar M=0,\\
 (\mathcal S+\delta)I'+\delta'I_\chi=0,\qquad(\mathcal S+\delta)I''+\delta'I'=0,\qquad\delta'I_V=\delta'I''=0 .
\end{gathered}                                                                                    \tag{6}
$$
*(a) For all $j$ and at first order in $h$ the functional $I_V+I_\chi+mI'+m^2I''$ is invariant
under $A_\mu\to A_\mu-\partial_\mu\omega$, $p\to p+m\omega$, $q\to q-m\omega$, and
$\delta_\varepsilon+m\delta'_\varepsilon$ is zero on the fields
$(-\partial\omega,m\omega,-m\omega)$.*

*(b) At $j=h=0$ the form of $I_\chi+m(M+\bar M)$ has a determinant in momentum space that is a
constant times a power of $k^2+\kappa_1m^2$. Add to $I_V+I_\chi+mI'+m^2I''$ the square of a
suitable combination $\mathbf G$ of $\partial\!\cdot\!A$ and $m(p-q)$. Then the determinant is a
constant times a power of $k^2+\kappa_2m^2$, for the bosons and for the fermions, and $\mathbf G$
on the fields of (a) is a constant times $(k^2+\kappa_2m^2)\,\omega$. The numbers
$\kappa_1,\kappa_2$ are not zero.*

*(c) At $h=0$ the sources occur in $I_V$ only in terms $\psi\bar\lambda f$, $\bar\psi\lambda\bar f$,
$V\lambda\bar\lambda$, and in terms with two sources $\psi,\bar\psi$ and two of the fields
$\lambda,\bar\lambda$, all without derivatives.*

*Proof.* By weight the sources in $I$ have total weight at most two, and those in (6) at most
$\frac52$. So (6) is a finite set of linear equations for finitely many coefficients. [The
checker](check_overlap_ward_numbers_dec26.py) contains rational solutions, and tests (6), (a) and
(b) on plane waves with random momenta and polarizations, for all sets of sources up to these
weights. (c) can be read off. $\square$

$I_\chi$ contains a definite improvement. It is the one that makes $I_\chi$ invariant under the
shift $(p,q)\to(p+\omega,q-\omega)$ with constant $\omega$. $I''$ is the square of $A$, and $I'$
the coupling of Stückelberg. The masses $M,\bar M$ and $I',I''$ break no part of (6). This is what
we use. The operator $\mathcal S_\varepsilon$ comes from the interacting theory. So (6) is also an
independent test of the contacts.

**One loop.** Let $I=\frac12\langle\Phi,\mathbf K\Phi\rangle$ be one of the two forms in (b),
where $\mathbf K$ contains the square of the gauge condition, and choose the sign of $m^2$ such
that the zeros are at $k^2=-m_*^2$ with $m_*>0$. $m$ is real or imaginary, separately for the two
forms. The coefficient of a set of labels in $-\frac12\operatorname{STr}\log\mathbf K$ is a sum of
rings. For labels $A_K$ with momenta $l=(l_i)$, of total momentum zero, it is formally
$\int d^4k\,w_K(k;l)$. $w_K$ is a rational function, homogeneous of degree $-\sigma_K$ in
$(k,l,m)$, smooth for real $k$ and small $l$. Let $\tau_K$ be the Taylor polynomial in $l$ at
$l=0$ up to the order $4-\sigma_K$, or zero if $\sigma_K>4$. Then
$$
     W^m(A_K)(l)=\int d^4k\,(1-\tau_K)\,w_K(k;l)                                                          \tag{7}
$$
converges, because each order in $l$ lowers the degree in $k$ by one. For one label $\Theta$ and
labels $A_K$ use the same with the same $\sigma_K$. This defines $W_0^m[j]$ and $W_1^m[h;j]$.

**Lemma 3.** *$S_\varepsilon W^m_0+W^m_1[\theta_\varepsilon(j);j]=0$ exactly.*

*Proof.* Let $\mathbf M$ be the matrix of $\delta_\varepsilon$, or of
$\delta_\varepsilon+m\delta'_\varepsilon$. By (6)
$\mathcal S\mathbf K=-(\mathbf M^T\mathbf K_I+\mathbf K_I\mathbf M)$, where $\mathbf K_I$ is
$\mathbf K$ without the gauge condition $\mathbf G^T\mathbf G$. Formally
$$
  -\tfrac12\mathcal S\operatorname{STr}\log\mathbf K=\operatorname{STr}\mathbf K^{-1}\mathbf K_I\mathbf M
      =\operatorname{STr}\mathbf M-\operatorname{STr}\mathbf K^{-1}\mathbf G^T\mathbf G\mathbf M .                       \tag{8}
$$
Let $\mathbf R$ be the map $\omega\mapsto(-\partial\omega,m\omega,-m\omega)$ of (a). Then
$\mathbf K_I\mathbf R=0$, so $\mathbf K\mathbf R=\mathbf G^T\mathbf G\mathbf R$ and
$\mathbf K^{-1}\mathbf G^T=\mathbf R(\mathbf G\mathbf R)^{-1}$. $\mathbf G\mathbf R$ does not
contain $j$ or $h$, and it is a multiple of $k^2+m_*^2$. So (8) holds at first order in $h$ too.
By (a) $\mathbf M\mathbf R=0$. So the last term of (8) is
$-\operatorname{STr}(\mathbf G\mathbf R)^{-1}\mathbf G\mathbf M\mathbf R=0$.

These equations hold for the integrands, up to the cyclic property of the trace. So the integrand
of the left side of the lemma is $\operatorname{STr}\mathbf M$ plus a finite sum of terms
$g(k+v(l);l)-g(k;l)$ with $v(l)$ linear. For labels $A_K$ and $\varepsilon$ put
$D=\frac92-\sigma_K$, an integer. $g$ is homogeneous of degree $D-4$ in $(k,l,m)$. The operator
$\mathcal S$ preserves the weight and does not contain $m$. So it commutes with the Taylor
subtraction, if on its result $\tau$ is the Taylor polynomial up to the order $D$. A diagonal
entry of $\mathbf M$ maps a field to itself, so the weight of the sources in it and the powers of
$k,l$ and $m$ add up to zero. The powers are not negative. So $\operatorname{STr}\mathbf M$
contains only $\varepsilon$ with one current and no momentum. This is a constant with $D=4$, and
$1-\tau$ removes it. If $D<0$ then $g$ decays faster than $|k|^{-4}$ and the integral of the
difference is zero. Otherwise write $g=\sum_ng_n$ with $g_n$ of degree $n$ in $l$, and
$g'=(1-\tau)g$. Then
$$
  (1-\tau)\big\{g(k+v;l)-g(k;l)\big\}=g'(k+v;l)-g'(k;l)
      +\sum_{n\le D}\Big\{g_n(k+v)-\sum_{r\le D-n}\tfrac1{r!}(v\!\cdot\!\partial_k)^rg_n(k)\Big\} .                    \tag{9}
$$
$g'$ is integrable, so the first two terms cancel in the integral. The bracket is an
integral over $t\in[0,1]$ of $(v\!\cdot\!\partial)^{D-n+1}g_n(k+tv)$ with a weight. This is the
derivative of a function that is $O(|k|^{(D-4-n)-(D-n)})=O(|k|^{-4})$. By Gauss its integral over
a ball of radius $\varrho$ is $O(\varrho^{-1})$. So the integral of (9) is zero. $\square$

**Test functions.** Let $\mathcal Q_K$ be the space of $Q\in C_c^\infty((\mathbb R^4)^K)$ with
$\partial^kQ=0$ on the total diagonal for $|k|\le4-\sigma_K$. A translation invariant local
functional with at most $4-\sigma_K$ derivatives is zero on $\mathcal Q_K$. For a local operator
such as $S_\varepsilon$ let $S^\top$ be the transposed operator on finite collections
$\Phi=(\Phi_K)$ of test functions of the positions of $\varepsilon$ and $A_K$. It is defined by
$\langle S_\varepsilon F,\Phi\rangle=\sum_{K'}F(A_{K'})\big((S^\top\Phi)_{K'}\big)$. $\theta^\top$
is the same for $F\mapsto F[\theta_\varepsilon(j);j]$.

**Lemma 4.** *For $Q\in\mathcal Q_K$ the values $W_0^m(A_K)(Q)$ of the two forms have limits as
$m\to0$. They are $W^\chi(A_K)(Q)$ for the first and $W^V(A_K)(Q)+W^\chi(A_K)(Q)$ for the second
form, where $W^V,W^\chi$ are the rings of $I_V$ and $I_\chi$. They are continuous in $\|Q\|_{C^M}$
for some $M$ and supports in a fixed ball. If $\theta^\top\Phi=0$ and
$(S^\top\Phi)_{K'}\in\mathcal Q_{K'}$ for all $K'$, then*
$$
                 \sum_{K'}W^V(A_{K'})\big((S^\top\Phi)_{K'}\big)=0 .                                             \tag{10}
$$

*Proof.* Polynomials in $l$ of degree at most $4-\sigma_K$ vanish on $Q$. So in (7) we can leave
out $\tau_K$ for $|k|<1$. For $|k|>1$ and $|k|>2\max|l_i|$, up to a constant, the integrand is at
most $C(1+|l|)^M|k|^{-5}$. Here $\sigma_K$ is an integer, because the number of currents is even.
In the rest of the region use the following bound. The entries of $\mathbf K^{-1}$ at $j=h=0$ are
homogeneous in $(k,m)$, and by Lemma 2 (b) they are polynomials in $k,m$ divided by powers of
$k^2+m_*^2$, without a power of $1/m$. The lowest dimension of a field is one. So uniformly in
$m\le1$ they are at most $C(1+|k|)^C|k|^{-2}$, and they converge for $k\ne0$. In a ring with $n$
propagators the momenta $k_1,\dots,k_n$ of the propagators are independent variables, in place of
$k$ and the independent $l_i$. So the product of the $|k_i|^{-2}$ is locally integrable. With the
decay of $\widehat Q$ the integrand is dominated, uniformly in $m\le1$. At $m=0$ the vector and
the chiral multiplet decouple. (10) follows from Lemma 3 for both forms, and the difference of the
results. $\square$

**Lemma 5.** *(a) $W^V(A_K)$ is zero if $K$ contains $\chi$ or $\bar\chi$, or if the numbers of
$J$ and $\bar J$ in $K$ are different. $W^V(A_K)(Q(\cdot/\lambda))=\lambda^{\sigma_K}W^V(A_K)(Q)$
for $Q\in\mathcal Q_K$ and $\lambda>0$.*

*(b) Let $K$ be the disjoint union of nonempty sets $I_1,\dots,I_n$ with $n\ge2$. Let $\Phi$ have
support in a fixed ball where the distances between these clusters are at least $r$, and where
$I_1$ has diameter at most $\delta\le r\le1$. Let $\|\Phi\|_{\delta,M}$ be the supremum of the
derivatives up to the order $M$, with a factor $\delta$ for each derivative in the differences of
the positions in $I_1$. For some $M$ and $C$*
$$
           |W^V(A_K)(\Phi)|\le C\,r^{-C}\,\delta^{\sigma_{I_1}-1}\,\|\Phi\|_{\delta,M} .                                   \tag{11}
$$

*(c) $W^V$ at separated points is a third of the connected function of the free fields
$S^1,\bar S^1,R^0$ of (7) and Theorem 2 of the algebra note, up to a factor
$\kappa^{n_J-n_{\bar J}}$ that is one by (a).*

*Proof.* (a) The first statement is Lemma 2 (c) and the invariance of $I_V|_{h=0}$ under a phase
of $\lambda$ and $\psi$. The rings are homogeneous. In the rescaled function the boundary $|k|=1$
in the proof of Lemma 4 moves. This changes the result by polynomials of degree at most
$4-\sigma_K$, which vanish on $Q$.

(b) In position space a ring is a product of propagators $P_i(x_{i+1}-x_i)$. They are homogeneous
distributions, smooth away from zero. Each end of a line is $f$ or $\bar f$, of dimension two, or
$\lambda,\bar\lambda$, of dimension $\frac32$. $D$ does not couple to the sources at $h=0$. A
propagator with ends of dimensions $w,w'$ has the degree $-w-w'$. $\langle ff\rangle$ and
$\langle\bar f\bar f\rangle$ are multiples of $\delta(x)$. The terms of $I_V$ with two currents
put two labels at one point and count as a propagator $\delta(x)$. A ring visits all labels and at
least two clusters. So on the support of $\Phi$ at least two lines join different clusters. These
lines are smooth there. The lines inside $I_1$ form open chains. The differences along open chains
are independent variables. So the product is a tensor product of homogeneous distributions, times
a smooth function with derivatives at most $Cr^{-C}$. There is no further singularity. Let there
be $s\ge1$ chains, where a single point is a chain. Scale the $|I_1|-1$ differences by $\delta$.
The integration gives $\delta^{4(|I_1|-1)}$, and the lines inside give $\delta$ to the power minus
the sum of their dimensions. This sum is $\sum_{i\in I_1}w_i$ minus the dimensions of the $2s$
outer ends, which are at least $3s$. So the exponent is at least
$4(|I_1|-1)-\sum_{I_1}w_i+3=\sigma_{I_1}-1$.

(c) At separated points the rings are Wick contractions of the terms of first order in the
sources. By Lemma 2 (c) these are $J^V\propto\bar\lambda f$, $\bar J^V\propto\lambda\bar f$ and
$R^V\propto\lambda\bar\lambda$, each with the one possible coupling. The free fields
$S^1,\bar S^1,R^0$ are the same monomials in $X$ and $F$, summed over three colors. The
propagators $\langle\lambda\bar\lambda\rangle$ and $\langle f\bar f\rangle$ are fixed up to
factors by covariance and homogeneity, and the factors can be absorbed in the letters. So
$J^V=\kappa_JS^1$, $\bar J^V=\bar\kappa_J\bar S^1$ and $R^V=\kappa_RR^0$ for one color, and all
three factors are different from zero. Use (10) with functions $\Phi$ that vanish near the total
diagonal, with $\varepsilon$ constant near one label. For the label $R$ there is no $\Theta$ in
(3), and one gets the flux $\mathsf q_\alpha R^V=J^V_\alpha$, since $\chi$ and $\bar\chi$ vanish
here. For the labels $J$ and $\bar J$ combine $\bar\varepsilon$ and $\varepsilon$ such that
$\Theta$ cancels. This gives the difference of the two equations in the second line of (17) of the
algebra note,
$\bar{\mathsf q}_{\dot\alpha}J^V_{\mu\alpha}-\mathsf q_\alpha\bar J^V_{\mu\dot\alpha}=a\sum_\nu t^\nu_{\alpha\dot\alpha}\mathcal C^1_{\mu\nu}(R^V)$.
The free fields $S^1,\bar S^1,R^0$ obey the same two equations, as limits of (17) there, and
$\mathcal C^1(R^0)\ne0$. So $\kappa_J\kappa_R=\kappa_J$ and $\kappa_J\bar\kappa_J=\kappa_R$. So
$\kappa_R=1$ and $\kappa_J\bar\kappa_J=1$. A ring has one color trace, which gives three equal
terms. $\square$

## 3. Short distances with coinciding points

**Scaling.** For $\Phi\in C_c^\infty((\mathbb R^4)^K)$ put
$$
     W^q(A_K)(\Phi)=a_q^{-\sigma_K}\,W(A_K)\big(\Phi(\cdot/a_q)\big),\qquad
     W^{q+J}(A_K)(\Phi)=L^{J\sigma_K}\,W^q(A_K)\big(\Phi(L^J\,\cdot)\big) .                                   \tag{12}
$$
These are the connected values of labels normalized at the scale $a_q$. We call a sequence *fast*
if for each $u<1$ it is at most $C_ue^{-(\log x_q)^u}$. By (1) of the short-distance note a fast
sequence remains fast after multiplication by $p_q$, and so do its positive powers. $E_q$ is a
fast sequence that can increase finitely often.

**Theorem 2.** *Let $|K|\ge2$, and let the $A_i$ be currents and bilinears. For some $M$ and all
$Q\in\mathcal Q_K$ with support in a fixed ball*
$$
      \boxed{\ \big|W^q(A_K)(Q)-3\,W^V(A_K)(Q)\big|\le E_q\,\|Q\|_{C^M}\ } .                                     \tag{13}
$$

So the connected functions of currents and bilinears tend to those of three free vector multiplets
at coinciding points as well, up to local terms at the total diagonal. The short-distance note has
this for separated supports.

**Lemma 6 (labels).** *$\Phi_q(J)=e^{\mathrm i\vartheta_q}(S^1+O(E_q))$,
$\Phi_q(\bar J)=e^{-\mathrm i\vartheta_q}(\bar S^1+O(E_q))$, $\Phi_q(R)=R^0+O(E_q)$, and
$\Phi_q(\chi),\Phi_q(\bar\chi)=O(E_q)$.*

*Proof.* By Theorem 1 of the short-distance note $\epsilon_q$ in (6) of the algebra note is fast.
By Theorem 4 of the short-distance note $\Phi_q(J)=\lambda_q(S+O(E_q))$ with a number $\lambda_q$,
and $\Phi_q(\bar J)$ is its reflection. By Theorem 2 there
$\{\mathsf q,\bar{\mathsf q}\}\varphi=a\,\partial\varphi$ exactly. Insert this in (6) there with
all profiles at the scale $a_q$. The fluxes of $S^1,\bar S^1$ obey the same relation. So
$|\lambda_q|^2a\,\partial\Phi_q(\varphi)=a\,\partial\Phi_q(\varphi)+O(E_q)|\Phi_q(\varphi)|$.
Since $\partial B\ne0$ for each free bilinear $B\neq0$, one has $|\lambda_q|=1+O(E_q)$. This is
the first statement. It makes the $o(1)$ in (7) and (8) there fast. Take the first equation of
(17) there. In the part $(1,\frac12)$ it gives $\zeta_q\mathsf q^0R^0=S^1+O(E_q)$ for
$\Phi_q(R)=\zeta_qR^0$, and $\zeta_q\to1$. In the part $(0,\frac12)$ the current is
$r\bar\Lambda$, and $S$ has no such part. So $\Phi_q(r\bar\Lambda)=O(E_q)$. Now
$r\bar\Lambda=\bar{\mathsf q}\bar\chi$. The free limit of $\bar\chi$ is a multiple of $B_2$, and
$\bar{\mathsf q}^0B_2\ne0$. So $\Phi_q(\bar\chi)=O(E_q)$ by (8). For $\chi$ take the mirror image.
$\square$

**Lemma 7 (separated labels).** *Let $\Phi$ have support in a fixed ball where all distances are
at least $r\le1$. Then $|W^q(A_K)(\Phi)-3W^V(A_K)(\Phi)|\le E_q\,r^{-C}\|\Phi\|_{C^M}$, with $C,M$
and $E_q$ independent of $r$.*

*Proof.* With a partition into balls of radius $r/8$ and Fourier series $\Phi$ is a sum of
products of profiles, at the cost $r^{-C}\|\Phi\|_{C^M}$. Use Theorem 1 of the short-distance note
with $\delta_1$ of order $r$. Its constant depends on $\delta_1$. We go through the proof.

* In its Lemma 1 the separation enters only in $c_1$, which can be taken proportional to
  $\delta_1$. $K_0$ is fixed by $E_s\ge C\log p_q+C(s-q)$. So
  $K_0\le C(1+\log\log x_q)+C\log(1/\delta_1)$, and $(CL)^{K_0}\le p_q\delta_1^{-C}$. All bounds
  hold with $\hat p=p_q\delta_1^{-C}$ in place of $p_q$, where $p_s$ for $s>q$ is still paid by
  the cover.
* Its Lemma 2 and Theorem 2 use the separation only through Lemma 1. $s_0$ does not depend on it,
  and $r=1/\hat p$ in (9) there.
* Its §§4–5 do not use disjoint supports.
* In its §6 one needs $K\ge2K_0$. The lattice propagators are compared at a distance of at least
  $\delta_1/\varepsilon$, with a relative error $C\varepsilon\,\delta_1^{-C}$.

* In its §§4–5 $p_q$ is a constant of one step, and the profiles enter only through their norms.
  So $\hat p$ occurs in the result only to a bounded power, and not to a power that grows with
  $K$.

So for $K\ge2K_0$ the error is $E_q\delta_1^{-C}$. If $K<2K_0$, then $\log(1/\delta_1)\ge cK$ for
$q\ge q_0(K)$, where $c$ does not depend on the choice of $u<1$ there, and the bound $\hat p$ on
both sides is at most $E_q\delta_1^{-C'}$ with a larger $C'$. The supremum over $\delta_1$ of the
error times $\delta_1^{C'}$ is then one fast sequence. The connected values are polynomials in the
values of products. Insert Lemma 6 and Lemma 5 (c). By Lemma 5 (a) the phases cancel. $\square$

**The scheme at the scale $q$.** Let $T^{[q]}$ be the scheme in the proof of Lemma 2 of the note
on coinciding points. Its arrays obey (8) there: with labels normalized at $q$ their suprema over
roots are at most $p_qL^{-(\sigma_I-\kappa)(s-q)}$ for $s\ge q$, and their sums over roots,
together with the scalars, at most $p_qL^{-\frac{29}{10}(q-s)}$ for $s<q$. This holds on
overlapping profiles.

**Lemma 8.** *On currents and bilinears $T=(T^{[q]})^u$, where $u_B$ contains a field only for
pairs $B$ of currents. There $u_B(\Phi)=O(v;\Phi|)$ plus numbers, with a bilinear $v$. If both
currents are normalized at $q$ then $|\Phi_q(v)|\le p_q$. The numbers in $u_B$ have at most
$4-\sigma_B$ derivatives.*

*Proof.* By the proof of Lemma 2 there $T$ and $T^{[q]}$ are related by (4) there. The fields in
$u_B$ have dimension at most $4-\sigma_B$, and the numbers have at most $4-\sigma_B$ derivatives,
by Lemma 1 (a), (b) there and the paragraph on numbers. As in Lemma 1 of the contacts note a field
can occur only for two currents, with $w'=3$ and no derivative. $T^{[q]}$ is covariant and obeys
(10) there. By Theorem 5 there the identity (13) there holds for $T^{[q]}$ with some
$c^{[q]},c'^{[q]}$. Take its connected values with one bilinear $B(g)$, all profiles at the scale
$a_q$, and $B$ at distance one in units of $a_q$. The left side is a value of three labels of
$T^{[q]}$ on one patch of size $O(a_q)$. Its total scalars are at most $p_q$: for $s<q$ by (8),
and for $s\ge q$ by the Taylor remainder, as in the paragraph on scalars there. By Theorem 2 of
the short-distance note, whose proof holds on overlapping profiles, the value is at most $p_q$.
The flux is a combination of $\Theta$ and derivatives of $R$, and for equal currents of
derivatives of $\varphi,\bar\varphi$. Its size is that of the value of two normalized labels too,
by the same estimate with a function of $x$ that is one near the second current. So the values of
$c^{[q]}$ are at most $p_q$. By Theorem 1 of the short-distance note the matrix of two-point
functions of the normalized elements of $V_3$ tends to that of the free bilinears at suitable
profiles, which is not degenerate. So the normalized coordinates of $c^{[q]}$ are at most $p_q$,
and the same holds for $c'^{[q]}$. By Theorem 3 (b) of the contacts note the change to (S1) is
$u=\frac12(c'^{[q]}-c^{[q]})$ or $-c^{[q]}$, and all products with (S1) agree up to numbers.
$\square$

A number for a set $B$ multiplies the product of the other labels. So it drops out of $W(A_K)$ for
$K\ne B$, and for $K=B$ it adds a functional with support on the total diagonal. This is zero on
$\mathcal Q_K$ by the last statement of Lemma 8. The fields in $u_B$ replace some disjoint pairs
of currents by one bilinear at their common point. This keeps $\sigma$.

**Lemma 9 (clusters).** *Let $\delta=L^{-J}\le1$ and $n\ge1$. Let $\Phi,I_1,\dots,I_n,r$ and
$\|\Phi\|_{\delta,M}$ be as in Lemma 5 (b). For $n=1$ let $\Phi\in\mathcal Q_K$ and $r=1$. For $M$
and $C$ large*
$$
  |W^q(A_K)(\Phi)|\le p_q\,r^{-C}\,\delta^{\sigma_{I_1}-\frac54}\,\|\Phi\|_{\delta,M}\quad(n\ge2),\qquad
  |W^q(A_K)(\Phi)|\le p_q\,\delta^{\sigma_K-4-\frac14}\,\|\Phi\|_{\delta,M}\quad(n=1) .                              \tag{14}
$$

*Proof.* The product factorizes over the clusters. Put $q'=q+J$. By Lemma 8 we can use $T^{[q']}$
in $I_1$ and $T^{[q]}$ in the other clusters. If a pair of currents is replaced by a bilinear,
then the function is restricted, and the estimate is the same with fewer labels. In $I_1$ the new
bilinear $v$ has $|\Phi_{q'}(v)|\le p_{q'}\le C_\kappa p_q\delta^{-\kappa}$, for each $\kappa>0$.
If it is the only label in $I_1$, it is evaluated on a profile at the scale $a_q$. By (12) of the
step note, with (3) of charged powers, $|\Phi_q(v)|\le C_\kappa\delta^{-\kappa}|\Phi_{q'}(v)|$.
The estimate below without patches at the scale $\delta$ then gives $p_qr^{-C}\delta^{-2\kappa}$.
This is less than the claim, because then $\sigma_{I_1}=1$. For $n=1$ a single label gives zero.

*Patches.* Decompose $\Phi$ by a partition of unity for the position of $I_1$ at the scale
$\delta$, and for all positions at the scale $r/8$. Expand in Fourier series. There are
$Cr^{-C}\delta^{-4}$ patches. On each the function is a sum of products of profiles
$\phi_i((y_i-x)/\delta)$ for $i\in I_1$ and $\phi_i(y_i)$ for the others, with total weight
$Cr^{-C}\|\Phi\|_{\delta,M}$. A label in $I_1$ normalized at $q$ is $\delta^{\sigma_i}$ times the
label normalized at $q'$. By Lemma 6 its coefficients are bounded, and those of a new bilinear
cost $p_q\delta^{-\kappa}$. So it is enough to show for one patch, with labels normalized at $q'$
in $I_1$ and at $q$ in the other clusters, that the connected value $\mathsf c$ of the product
obeys
$$
   |\mathsf c|\le p_q\,r^{-C}\,\delta^{\frac{14}5-\frac1{25}}\quad(n\ge2),\qquad|\mathsf c|\le p_q\,\delta^{-\frac15}\quad(n=1) .                \tag{15}
$$
Let $\kappa>0$ be small, depending on $|K|$. By (1) of the short-distance note
$p_s\le C_\kappa p_qL^{\kappa(s-q)}$ for $s\ge q$. Let $\hat p=p_qr^{-C}$.

*Arrays.* For sets $I$ inside one cluster use (8) of the note on coinciding points, at $q'$ for
$I\subset I_1$ and at $q$ for the others. For $s$ above the starting level of a cluster its sums
over roots are at most $p_sL^{4(s-q)}$. Let $D_s(I)=L^{-\frac{29}{10}\max(q'-s,0)}$ if $I$ meets
$I_1$, and $L^{-\frac{29}{10}\max(q-s,0)}$ otherwise. We claim for sets $I$ that meet at least two
clusters, for the sums over all roots,
$$
     |A_s(I)|_1+|W_s(I)|_1\le\hat p\,L^{C\kappa J}\,D_s(I),\qquad\text{with an additional factor }e^{-E_s}\text{ if }s\ge q+K_0 ,          \tag{16}
$$
where $E_s=c\,r\,L^{19(s-q)/20}/b_q$ and $K_0\le C(1+\log\log x_q)+C\log(1/r)$. The power in
$\hat p$ and the constant $C$ in $L^{C\kappa J}$ increase with $|I|$, because products of up to
$|I|$ factors occur. For such sets there is no subtraction and no input at level $N$. The
recursion is that in the proof of Lemma 1 (c) of the short-distance note,
$$
    |A_s(I)|_1\le\tfrac12L^{-\frac{29}{10}}|A_{s+1}(I)|_1+\sum_{\{I_j\},\,m\ge2}p_s\prod_{j=1}^m|A_{s+1}(I_j)|_1 .                                   \tag{17}
$$
For $s\ge q$ an entry has descendants in two supports at a distance of at least $ra_q/2$. So its
cover is at least $4E_s$, and one gains $e^{-8E_s}$. For $s\ge q+K_0$ this pays $p_s$ and all sums
$L^{4(s-q)}$, and one factor in each product meets $I_1$ if $I$ does, with
$D_{s+1}(I_j)\le L^{29/10}D_s(I)$. This gives (16) by induction in $|I|$ and downwards in $s$. For
$q\le s<q+K_0$ there are $K_0$ steps with bounded constants per step and products of proper
subsets. They cost $\hat p\,L^{C\kappa J}$, and the linear term carries the factor in $D_s$. For
$s<q$ each product has two factors that decay, and one of them has the factor $D_{s+1}$ of $I_1$
if $I$ meets it. The sum over $s$ converges. The scalars are produced in the same step and have
the same bound.

*Scalars.* Let $w_I$ be the total scalar of $I$, minus the mean if $|I|=1$. If $I$ meets $I_1$ and
another cluster, then $D_s(I)\le\delta^{29/10}L^{\frac{29}{10}\max(s-q,0)}$. For $s<q+K_0$ the
last factor is at most $\hat p$, and for $s\ge q+K_0$ it is paid by $e^{-E_s}$. For $s<q$ use
$D_s=\delta^{29/10}L^{-\frac{29}{10}(q-s)}$. So $|w_I|\le\hat pL^{C\kappa J}\delta^{29/10}$. For
$I\subset I_1$ it is at most $p_{q'}$, and for the others at most $\hat p\,L^{C\kappa J}$.

*Words.* As in the proof of Theorem 2 of the short-distance note let $\mathcal W(A)$ be the
coefficient of $\prod_{i\in A}\eta_i$ in $\exp(\sum\eta_iO_i-\sum_Iw_I\eta_I)$, where in each
cluster the products are those of $T^{[q']}$ or $T^{[q]}$. Then for $A\ne\varnothing$
$$
    |\omega_\infty(\mathcal W(A))|\le\hat p\,L^{C\kappa J}\,\big(a_q\delta_A\big)^{14/5},\qquad
      \delta_A=\delta\ \text{if }A\cap I_1\ne\varnothing,\quad\delta_A=1\ \text{otherwise}.                                      \tag{18}
$$
The proof is the one there with other weights. Put reflected images of the word in all cells of
the filled torus. For a set $I$ of labels $(i,c)$ let
$$
     \Omega_s(I)=\varrho^{|I|}\prod_c\Lambda_s(I,c),\qquad
     \Lambda_s(I,c)=L^{\frac{14}5\max(q_*-\max(s,s_0),0)} .                                                       \tag{19}
$$
The product is over the cells that occur in $I$, and $q_*=q'$ if $I$ contains a label of $I_1$ in
the cell $c$, and $q_*=q$ otherwise. Since $\Lambda\ge1$, the weight of a union is at most the
product of the weights. Let $g_s$ be the supremum over roots of the sum of $\Omega_s(I)|A_s(I)|$
over sets in one cell. By (16), by (8) for one cluster, and since currents and bilinears have
$\sigma\ge\frac12$, one has $g_s\le\varrho\,\hat p\,L^{C\kappa J}$ at all levels, and for
$s\ge q'$ there is the factor $L^{-(\frac12-\kappa)(s-q')}$. For sets that meet two clusters and
$q'\le s<q+K_0$ this factor is at least $1/\hat p$, and for larger $s$ it follows from (16). So
$p_s\,g_{s+1}\le\frac14$ if $\varrho=(\hat p\,L^{C\kappa J})^{-1}$ with a large power. For sets in
$m\ge2$ cells one step changes the weight by at most $L^{14m/5}$, and the cover gives
$e^{-2c_0(m-1)L^{19s/20}}$ for $s\ge s_0$. So (11) there holds. In the coefficient of all labels
each cell contains the full set $A$. If $A$ meets $I_1$, then for each cell at least one of the
sets contains a label of $I_1$ in it. So the value of the filled torus is at most
$\big(C\varrho^{-|K|}\Lambda^{-1}\big)^{M_c^4}$ with $\Lambda=L^{\frac{14}5(q'-s_0)}$, or
$L^{\frac{14}5(q-s_0)}$ if $A$ does not meet $I_1$. The chessboard estimate gives (18).

*End.* The generating polynomial of the product is
$\exp(\sum_Iw_I\eta_I)\big(1+\sum_{A\ne\varnothing}\omega_\infty(\mathcal W(A))\eta_A\big)$, up to
signs. So $\mathsf c$ is $w_K$ plus a sum over partitions of $K$ into sets $A_1,\dots,A_l$ of
products of the numbers (18). For $n\ge2$ the set $K$ meets $I_1$ and another cluster, and in each
partition one $A_i$ meets $I_1$. This is the first bound in (15), for $\kappa$ small. For $n=1$
use $|w_K|\le p_{q'}\le C_\kappa p_q\delta^{-\kappa}$. $\square$

**Proof of Theorem 2.** *Separated clusters.* We claim: if $\Phi$ has support in a fixed ball
where $n\ge2$ clusters $I_1,\dots,I_n$ have distances at least $r\le1$, then
$$
     |W^q(A_K)(\Phi)-3W^V(A_K)(\Phi)|\le E_q\,r^{-C}\,\|\Phi\|_{C^M} .                                               \tag{20}
$$
For finitely many $q$ this follows from (2) of the note on coinciding points and (11). So we can
take $q$ large. Use induction in $|K|$, and for fixed $|K|$ downwards in $n$, for all labels and
components at once. For $n=|K|$ this is Lemma 7. Let $n<|K|$ and $|I_1|\ge2$. Let $c_2>0$ be a
small number, and let $\delta=L^{-J}$ be $r\,E_q^{c_2}$ up to a factor $L$, and less than $r/4$.
Let $\eta$ be a smooth function on $\mathbb R$ with compact support that is one near zero.

*$I_1$ is not a pair of currents.* Then $\sigma_{I_1}\ge\frac32$. Let $\eta_\delta$ be
$\eta(\delta^{-2}\sum_{i,j\in I_1}|y_i-y_j|^2)$. On the support of $1-\eta_\delta$ the positions
in $I_1$ fall into two sets at a distance of at least $c\,\delta$. With a partition of unity the
claim for $n+1$ clusters gives the error $E_q(c\,\delta)^{-C}\|\Phi\|_{C^M}$ for
$(1-\eta_\delta)\Phi$. By (14) and (11) both terms in (20) are at most
$p_qr^{-C}\delta^{1/4}\|\Phi\|_{C^M}$ on $\eta_\delta\Phi$. For small $c_2$ the sum is of the form
(20).

*$I_1$ is a pair of currents.* Let $j_\rho$ be at $x$, $j'$ at $y$, and $B$ the other labels at
$z$. Put $\Phi_0(y,z)=\Phi(y,y,z)$ and $\eta_\delta=\eta(\delta^{-2}|x-y|^2)$. Write
$\Phi=(1-\eta_\delta)\Phi+\eta_\delta(\Phi-\Phi_0)+\eta_\delta\Phi_0$. The first term is as
before. The second is zero for $x=y$, so its norm $\|\cdot\|_{\delta,M}$ is at most
$C\delta\|\Phi\|_{C^{M+1}}$. By (14) and (11) both terms in (20) are at most
$p_qr^{-C}\delta^{3/4}\|\Phi\|_{C^{M+1}}$ on it. For the third term use the Ward identity. Let
$\Psi=(x-y)_\rho\,\eta_\delta\,\Phi_0$. Then
$\partial^x_\mu\Psi=\delta_{\mu\rho}\eta_\delta\Phi_0+(x-y)_\rho\,\partial_\mu\eta_\delta\,\Phi_0$.
The divergence of $j$ meets only the label $j'$. In (3) of the contacts note the terms with
$\Theta$ and with a derivative of $R$ contain $\Psi$ for $x=y$, which is zero. Only the term with
$p$ is left, and
$$
   W^q(j_\rho j'B)(\eta_\delta\Phi_0)=-\sum_\mu W^q(j_\mu j'B)\big((x-y)_\rho\,\partial_\mu\eta_\delta\,\Phi_0\big)
          +W^q(C_\rho\,B)(\Phi_0) .                                                              \tag{21}
$$
Here $C_\rho$ is a fixed bilinear. It is a component of $\pm a\,c^\circ(R)$ if $j,j'$ are of
different kinds, and zero otherwise. A number for a part of the labels drops out of the connected
value. A number for all labels has its support on the total diagonal, where $\Psi$ is zero. The
same equation holds for $W^V$ by (10): $\theta^\top\Psi=0$, because $\Psi=0$ for $x=y$ and $x$ is
separated from $z$, and $S^\top\Psi$ vanishes near the total diagonal. In the first term on the
right $|x-y|\ge c\,\delta$, so there are $n+1$ clusters. The second has $|K|-1$ labels in $n\ge2$
clusters. Both are covered by the induction.

*The total diagonal.* Let $Q\in\mathcal Q_K$ and $\delta$ as above with $r=1$. The function
$(1-\eta_\delta)Q$ is covered by (20) with $r=c\,\delta$. If $\sigma_K$ is not an integer, the
number of currents is odd and both sides are zero. Let $N=4-\sigma_K$, or $N=-1$ if $\sigma_K>4$.
Then $\|\eta_\delta Q\|_{\delta,M}\le C\delta^{N+1}\|Q\|_{C^{M+N+1}}$ and $\sigma_K-4+N+1\ge1$. By
(14) with $n=1$ the value $W^q(A_K)(\eta_\delta Q)$ is at most $p_q\delta^{3/4}\|Q\|_{C^{M+N+1}}$.
For $W^V$ divide $\eta_\delta Q$ into $C\delta^{-4}$ patches. By Lemma 5 (a) each gives at most
$C\delta^{\sigma_K+N+1}\|Q\|_{C^{M+N+1}}$. So (13) follows for small $c_2$. $\square$

## 4. The numbers of weight four

**Test functions from linear forms.** Let $\mathcal A_4$ be the space of all local functionals of
weight four that are linear in $\varepsilon$, and $\mathcal U_4$ the space of all pairs
$u=(u_0,u_1)$ of weight four, without a condition of covariance. In a term of an element of
$\mathcal A_4$ with the labels $A_K$ there are $D_K=\frac92-\sigma_K$ derivatives. So these terms
are pairings with homogeneous polynomials of degree $D_K$ in the momenta of $A_K$. Each linear
form $\ell$ on $\mathcal A_4$ is given by homogeneous polynomials $P_K$ of degree $D_K$ in the
differences of the position $y_0$ of $\varepsilon$ and the positions $y_i$ of $A_K$, with values
in the tensors of the labels: for each function $\Gamma$ of the positions that is symmetric in
them, with $\Gamma(z,\dots,z)=g(z)$
$$
      \langle a,P\,\Gamma\rangle=\ell(a)\int g\qquad(a\in\mathcal A_4) .                                          \tag{22}
$$
Indeed all $D_K$ derivatives have to act on $P_K$. For several equal labels take $P_K$ with the
symmetry of the labels, with the signs of odd ones. For the same reason
$\langle a,P\Gamma\rangle=0$ if $a$ has a weight below four.

**Lemma 10.** *Let $\ell(\mathcal S u)=0$ for all $u\in\mathcal U_4$. For each $n$ let
$\Gamma_n\in C_c^\infty((\mathbb R^4)^n)$ be symmetric in its $n$ positions, with
$\Gamma_n(z,\dots,z)=g(z)$. Let $\Phi=(P_K\Gamma_{|K|+1})_K$. Then $\theta^\top\Phi=0$ and
$(S^\top\Phi)_{K'}\in\mathcal Q_{K'}$ for all $K'$.*

*Proof.* Take $u=(0,u_1)$, where $u_1$ has the label $\Theta$ and labels $A_{K'}$. It has
$4-\sigma_{K'}$ derivatives. By (22) and (4) $u_1$ is paired with $\theta^\top P$. This is the sum
of the restrictions of $P_K$ to $y_0=y_i$, for $K=K'\cup\{i\}$ with a current $i$, contracted with
the tensors in (3). It is a homogeneous polynomial of degree $4-\sigma_{K'}=D_K$ in the
differences. For equal currents the restrictions agree, and give a multiplicity that does not
depend on $\Gamma$. The functionals $u_1$ for different $K'$ are independent, and the pairing is
zero for all of them. So this polynomial is zero for each $K'$. In $\theta^\top\Phi$ each
restriction has the factor $\Gamma_{|K'|+2}$ at $y_0=y_i$. Since $\Gamma_{|K'|+2}$ is symmetric,
this is the same function of the position of $\Theta$ and of the positions of $A_{K'}$ for all $i$
and for both currents. So $\theta^\top\Phi$ is this function times $\theta^\top P=0$.

Take $u=(u_0,0)$, where $u_0$ has the labels $A_{K'}$ and $4-\sigma_{K'}$ derivatives. The
operator $S_\varepsilon$ preserves the weight. So a term of $S^\top$ from $K$ to $K'$ has
$D_K-(4-\sigma_{K'})$ derivatives, and restricts some positions to a common point. As above
$(S^\top P)_{K'}$ is a homogeneous polynomial of degree $4-\sigma_{K'}$ that is zero. In
$(S^\top\Phi)_{K'}$ the terms where a derivative acts on some $\Gamma_n$ contain polynomials of
degree at least $5-\sigma_{K'}$. So their derivatives up to the order $4-\sigma_{K'}$ vanish on
the total diagonal. The other terms are the terms of $(S^\top P)_{K'}$ times restrictions of
functions $\Gamma_n$ with different $n$. Each of these is $g(z)$ plus a function that vanishes on
the total diagonal. So their sum vanishes on it to the order $4-\sigma_{K'}$ as well. $\square$

**Proof of Theorem 1 (a).** Let $\ell$ be as in Lemma 10. Pair (3) with
$P_K(y)\,\Gamma_{|K|+1}(y/a_q)=a_q^{D_K}\Phi_K(y/a_q)$. By (22) the right side gives
$a_q^4\,\ell(a_4)\int g$. On the left side the products with $\Theta$ drop out, by
$\theta^\top\Phi=0$. The rest is
$\sum_{K'}a_q^{4-\sigma_{K'}}W(A_{K'})\big((S^\top\Phi)_{K'}(\cdot/a_q)\big)$. So by (12), for
**every** $q$,
$$
      \ell(a_4)\int g=\sum_{K'}W^q(A_{K'})\big((S^\top\Phi)_{K'}\big) .                                                     \tag{23}
$$
The sets $K'$ with one label give zero. By Lemma 10 and Theorem 2 the right side tends to
$3\sum_{K'}W^V(A_{K'})((S^\top\Phi)_{K'})$. This is zero by (10). So $\ell(a_4)=0$ for all $\ell$
that vanish on $\mathcal S\,\mathcal U_4$, and hence $a_4=\mathcal S u$ with $u\in\mathcal U_4$.
$a_4$ and $\mathcal S$ are covariant under the proper signed permutations and the charge. So we
can take the mean of $u$ over this finite group. A term of weight four with a single source would
be a total derivative, so $u$ has none. The renormalization $-u$ removes $a_4$. By (4) it does not
change $a_2$ and $a_0$. $\square$

The products with $\Theta$ do not enter in (23), although they occur in the identity (3). This is
important. Their convergence at coinciding points would need another estimate, since $\Theta$ has
no spare dimension.

## 5. The numbers of weight two

Weight two is not seen in (23), because $\langle a_2,P\Gamma\rangle=0$. In this section $e=0$. By
Lemma 1 then $a_0=0$.

**The identity of $\Theta$.** For a vector field $\xi$ of compact support, of weight $-1$, insert
the divergence of $\xi^\nu\Theta_{\mu\nu}$. By (3) and (S3) of the contacts note there is a
derivation $\mathcal T_\xi$ with $\mathcal T_\xi\log Z=b_\xi$ at $h=0$. It moves the sources $j$
along $\xi$, rotates and scales them with the first derivatives of $\xi$, and gives the source
$\theta_\xi=\operatorname{sym}\partial\xi$ of $\Theta$:
$$
        W_0[\mathcal T_\xi j]+W_1[\operatorname{sym}\partial\xi;j]=b_\xi[j] .                                       \tag{24}
$$
Here $W_0[\mathcal T_\xi j]$ is the derivative of $W_0$ in the direction $\mathcal T_\xi j$. By
Theorem 1 of the note on coinciding points $b_\xi$ is a local functional of weight at most four,
linear in $\xi$. Under a renormalization it changes by
$u_0[\mathcal T_\xi j]+u_1[\operatorname{sym}\partial\xi;j]$.

**Lemma 11.** *Let $e=0$. After a finite renormalization by numbers $W_0$ and $W_1$ are invariant
under $\operatorname{Spin}(4)$, and the part of weight two of $b_\xi$ is zero.*

*Proof.* *Rotations.* For $g\in\operatorname{Spin}(4)$ let $T^g$ be the product that is rotated
with $g$, in its labels and its test functions. By Theorem 1 of the rotation note $\omega_\infty$
is invariant on words at separated points. So $T$ and $T^g$ are two products for the same
functional on such words. Compare them for sets $K$ of currents and bilinears and at most one
$\Theta$, by induction in $|K|$. Let $T$ be changed by the numbers found for smaller sets. This
does not change connected values of $K$. Then they agree away from the total diagonal, by
factorization. So with $\eta_q$ as in (16) of the contacts note their difference on $\Phi$ is that
on $\eta_q\Phi$, for each $q$. By Lemma 2 of the note on coinciding points, as in the proofs of
Theorem 2 (b) and Theorem 3 there, it is a local field of dimension $w'$ with $k$ derivatives,
$w'+k\le4-\sigma_K$, plus numbers. Fields can occur for a pair of currents, for $\Theta$ with one
label, and for $\Theta$ with two currents, with $k=0$. For a pair of currents (S1) fixes this
field. If $\Theta$ is in $K$, it is symmetric in the indices of $\Theta$ and changes $s_{\mu\nu}$
in (S2), or the contact in (S3), by itself. Now $T$ and $T^g$ both satisfy (S1)–(S3), with the
same tensors, since these are covariant under all rotations. So the field in their difference,
paired with each function on the diagonal, is zero. Hence
$$
   W_0[gj]=W_0[j]+c_g[j],\qquad W_1[gh;gj]=W_1[h;j]+c^1_g[h;j]
$$
with local functionals $c_g,c_g^1$. By (8) of the note on coinciding points and the paragraph on
numbers there the value of a product on $\Phi(\cdot/a_q)$ is at most $p_qa_q^{\sigma_K}$ if it
contains no $\Theta$, and at most $p_qL^{q/8}a_q^{\sigma_K}$ otherwise. A term with $k$
derivatives gives $a_q^{4-k}$. So the weights of $c_g$ and $c_g^1$ are at most four. These are
finitely many coefficients, continuous in $g$. Add $u_0=\int c_g\,dg$ and $u_1=\int c^1_g\,dg$
with the Haar measure. Then $W_0$ and $W_1$ are replaced by their means over
$\operatorname{Spin}(4)$, which are invariant.

*Killing fields.* Let $\xi=f\xi_0$ with $\xi_0(x)=Ax+v$, $A$ antisymmetric, and $f=1$ near the
support of $j$. We show $b_\xi[j]=0$. The first term in (24) is zero, because $W_0$ is invariant
under translations and rotations. In the second term $\operatorname{sym}\partial\xi$ has its
support where $\partial f\ne0$, away from $j$. It is the connected value of
$\Theta_{\mu\nu}(\partial_\mu(f\xi_{0\nu}))$ and $T(A_K)(\Phi)$. By the claim in the proof of
Theorem 4 of the note on coinciding points $T(A_K)(\Phi)$ can be replaced, inside $\omega_\infty$
with this one word and up to an arbitrarily small error, by a combination of numbers, bilinears
and products of fields of $\mathfrak M$ with disjoint supports. On these the flux of
$\xi_{0\nu}\Theta_{\mu\nu}$ is the derivative of a translation or a rotation, by Theorems 2, 4 and
5 of the algebra note. Its value in $\omega_\infty$ is zero, by Theorem 1 of the note on
translations and Theorem 1 of the rotation note. The flux of a number is zero, since $\Theta$ has
mean zero. So the part of $Z$ linear in this $h$ is zero, and $W_1$ is this part divided by
$Z[j;0]$.

*The symmetric form.* Let $b_\xi=\int\xi_\nu B_\nu[j]$ be the part of weight two, with $B_\nu$ a
polynomial in $j$ and its derivatives. It is covariant under $\operatorname{Spin}(4)$. For
constant $\xi$ it is zero for all $j$. So the polynomials of $B_\nu$ in the momenta $l_i$ vanish
if $\sum l_i=0$. They are in the ideal of the four components of $\sum l_i$. So
$B_\nu=\partial_\mu b_{\mu\nu}$ with local $b_{\mu\nu}$. For $\xi=Ax$ it follows that
$\int b_{\mu\nu}$ is symmetric for all $j$. So
$b_{\mu\nu}-b_{\nu\mu}=\partial_\lambda c_{\lambda\mu\nu}$ with
$c_{\lambda\mu\nu}=-c_{\lambda\nu\mu}$. The tensor
$$
    b'_{\mu\nu}=b_{\mu\nu}-\partial_\lambda d_{\lambda\mu\nu},\qquad
    d_{\lambda\mu\nu}=\tfrac12\big(c_{\lambda\mu\nu}-c_{\mu\lambda\nu}-c_{\nu\lambda\mu}\big)=-d_{\mu\lambda\nu}                 \tag{25}
$$
is symmetric and has the same divergence. So
$b_\xi=-\int\operatorname{sym}(\partial\xi)_{\mu\nu}\,b'_{\mu\nu}$. The renormalization $u_0=0$,
$u_1[h;j]=\int h^{\mu\nu}b'_{\mu\nu}[j]$ removes it. We can take the mean of $b'$ over
$\operatorname{Spin}(4)$. So the invariance is not lost. $\square$

**Consistency.** Let $\varepsilon_1,\varepsilon_2$ be two parameters, multiplied by odd constants,
so that $\mathcal S_{\varepsilon_i}$ are even. By (4) and Lemma 2 of the contacts note their
commutator at $h=0$ is again of this form,
$$
       [\mathcal S_{\varepsilon_1},\mathcal S_{\varepsilon_2}]=\mathcal S_{\eta}+\mathcal T_\xi\qquad(h=0),                          \tag{26}
$$
where $\xi$ is bilinear in $\varepsilon_1,\varepsilon_2$, and $\eta$ depends also on
$\psi,\bar\psi$ and is given by (6) there. Up to $|K|=2$ this is stated there for fields. We need
it for the sources, and for all $K$. For $|K|\ge3$ the contacts of a current with $\Theta$ and two
or more labels enter. They exist by Theorem 1 of the note on coinciding points. By the proof there
the difference of the two sides is a derivation that inserts at each set $K$ a local field which
vanishes in all words. For $K$ with one label the relation there holds between vectors. For
$|K|\ge2$ count the weight. The field is $\Theta$ without derivative, or
$\partial_\lambda R_\tau$, $\partial_\lambda\chi$, $\partial_\lambda\bar\chi$, a current without
derivative, or a bilinear without derivative. The coefficients of the independent symbols are
elements of $V_3$ and vanish as vectors. The rest is a class in $V_3$, $V_{7/2}$ or
$\mathcal V/\mathcal N$, for arbitrary values of the parameters and sources at one point. It is
enough that the classes $J_{\mu\alpha},\bar J_{\mu\dot\alpha}$, the bilinears, and
$\Theta_{\mu\nu},\partial_\lambda R_\tau,\partial_\lambda\chi,\partial_\lambda\bar\chi$ are
linearly independent. In $V_3$ and $V_{7/2}$ there are no null fields. $\partial\chi$ and
$\partial\bar\chi$ have another behavior under inversion than the others, and are independent by
their free limits. Suppose $h^{\mu\nu}\Theta_{\mu\nu}+k^{\lambda\tau}\partial_\lambda R_\tau=0$.
In the free limit the part of $\Theta^0$ quadratic in the curvature is symmetric, traceless and
not zero, and $R^0$ does not contain it. So $h$ is a multiple of $\delta$. Then
$k^{\lambda\tau}\partial_\lambda R^0_\tau$ is zero in the free theory, whose only relation of this
kind is $\partial\!\cdot\!R^0=0$. So $k$ is a multiple of $\delta$ as well. By (18) of the algebra
note $\Theta_{\mu\mu}$ and $\partial\!\cdot\!R$ are independent combinations of $F$ and $\bar F$.
If $F$ and $\bar F$ were proportional, both $\mathsf q$ and $\bar{\mathsf q}$ would vanish on $F$,
so $\partial F=0$, which is false for a nonzero class by its free limit. This proves (26).

Apply (26) to $\log Z$ at $h=0$. By (2) and (24)
$$
   \Big(S_{\varepsilon_1}a_{\varepsilon_2}+a^1_{\varepsilon_2}[\theta_{\varepsilon_1}(j);j]\Big)
     -\Big(S_{\varepsilon_2}a_{\varepsilon_1}+a^1_{\varepsilon_1}[\theta_{\varepsilon_2}(j);j]\Big)=a_{\eta}[j]+b_\xi[j] .              \tag{27}
$$
The terms with two $\Theta$ are symmetric in $1,2$ and cancel. All terms have a definite weight.
So (27) holds for the parts of weight two.

**Lemma 12.** *Let $a_\varepsilon[j]$ and $a^1_\varepsilon[h;j]$ be local functionals of weight
two and of charge zero modulo four that are invariant under $\operatorname{Spin}(4)$, with (27)
for $b_\xi=0$. Then $a=\mathcal Su$ for a pair $u$ of weight two.*

*Proof.* The spaces are finite-dimensional. The sources in a term have the total weight at most
$\frac52$, and a source has at most two units of charge per unit of weight. With $\varepsilon$ the
charge is at most six. So it is $0$ or $\pm4$. The invariants of $\operatorname{Spin}(4)$ are
contractions with $\epsilon_{\alpha\beta}$ and $\epsilon_{\dot\alpha\dot\beta}$. The checker
builds bases modulo total derivatives, from the values at random momenta and polarizations, and
solves (27) for each set of sources. The dimensions are

| charge | $a$ | $a^1$ | rank of $u\mapsto\mathcal Su$ | solutions $a$ of (27) | span of both |
|---|---:|---:|---:|---:|---:|
| $0$ | 174 | 886 | 96 | 26 | 96 |
| $4$ | 40 | 169 | 15 | 5 | 15 |
| $-4$ | 40 | 169 | 15 | 5 | 15 |

So all solutions are of the form $\mathcal Su$. The ranks are found in floating point arithmetic.
In each of them the smallest singular value that is counted and the largest one that is not are
separated by a factor of at least $10^4$. The tables of $\mathcal S$, $\mathcal T$ and $\eta$ in
the program are rational. A second program, written independently for the review in §8 with other
bases and exact arithmetic modulo the prime $1000033$, gives the same table. $\square$

The condition $b_\xi=0$ is needed. If a general $b_\xi$ is allowed, the solutions of charge zero
have dimension $101$ and contain all $\mathcal Su$. So there are five more. So the consistency
condition of $J$ and $\bar J$ alone does not suffice. The invariance under rotations and the
fluxes of $\Theta$ are used.

**Proof of Theorem 1 (b).** Apply Lemma 11. Then $W_0$ and $W_1$ are invariant under
$\operatorname{Spin}(4)$, and $\mathcal S$ is covariant by Theorem 1 of the contacts note. So
$a_\varepsilon[j]$ is invariant, and the part of $b_\xi$ of weight two is zero. $a^1$ exists by
Theorem 1 of the note on coinciding points with one label $\Theta$. Average (27) over
$\operatorname{Spin}(4)$. This replaces $a^1$ by its mean and changes nothing else. By Lemma 12
$a_2=\mathcal Su$, and the renormalization $-u$ removes $a_2$. The proof of (a) removes $a_4$,
which has another weight. By Lemma 1 $a_0=0$. So $a_\varepsilon[j]=0$, for $\varepsilon$ and
$\bar\varepsilon$ together. In a word with $W$ the numbers multiply the values of the remaining
labels, so they are absent there too. This is (5).

(c) The kernel of $u\mapsto\mathcal Su$ in weight two is found in the same computation. It is zero
for charge $\pm4$. For charge zero it has dimension seven. Its projection to $u_0$ has dimension
one, and the other six elements are functionals $u_1$ that vanish on all
$h=\theta_\varepsilon(j)$. $\square$

**Corollary 1.** *Let $e=0$ and let $E=T^\circ(A_1\cdots A_n)(\Phi)$ with currents and bilinears,
and any coincidences. Then $\omega_\infty(\mathsf q_\alpha E)=0$ and
$\omega_\infty(\bar{\mathsf q}_{\dot\alpha}E)=0$, where the flux is the sum over $I$ in (5) with
$p=0$, without numbers.*

*Proof.* $\mathsf q_\alpha E=J_\alpha(\partial f)E$ with $f=1$ near the support of $\Phi$. As in
the proof of Lemma 11 replace $E$ by words and numbers. By (27) in Theorem 2 of the cone note the
value of $\mathsf q_\alpha$ and $\bar{\mathsf q}_{\dot\alpha}$ on each word of $\mathfrak M$ is
zero, and this passes to smeared words by integration. On a number the flux is zero. $\square$

So all functions of currents and bilinears obey the integrated identities of supersymmetry, with
(12), (13) and Theorem 1 (c) of the contacts note as the only additional terms.

## 6. What this gives and what it does not

Let $e=0$ in the first four points.

* **E13.2.** The Ward identity of any number of currents $J,\bar J$ and bilinears on all
  coincidences is (5). It has no unknown coefficient. The remaining contacts are the fixed tensors
  of the contacts note. The numbers form a trivial cocycle. So there is no anomaly of this kind.
  For $e\ne0$ this is shown in weight four only.
* **E12.2.** The transformation of products with coincidences is complete, with the numbers.
* **E15.2.** The algebra of the sources (26) closes, and it has a solution in the renormalized
  functional: $W_0$ and $W_1$ obey $S_\varepsilon W_0+W_1[\theta_\varepsilon(j);j]=0$. This is a
  consistency statement for the renormalized sources, and not only for the classical ones.
* **E16.2.** All four supersymmetries hold in one scheme, with the numbers included.
* The short-distance limit of the connected functions of currents and bilinears holds at
  coinciding points (Theorem 2).

It does not give the following.

* The numbers in the divergence of $J$ beside $\Theta$ and other labels, that is $a^1$, and those
  of $\Theta_\nu$ in weight four. They are not shown to vanish in the scheme of Theorem 1. So a
  scheme in which the identities of $J$, $\bar J$ and $\Theta$ hold together without numbers is
  not constructed.
* Products with two $\Theta$ and further labels, products with $F,\bar F$, and labels outside the
  multiplet.
* Theorem 1 (b) without the hypothesis $e=0$. The vacuum energy note gives it for almost every
  coupling in an interval and a suitable sequence of periods.
* Cutoffs on all pairs at once, and a comparison with the original marked lattice functional.
  Uniqueness of the limit.
* The value of the free coefficient in Theorem 1 (c), and the freedom in weight four. In weight
  two there are also six invariant functionals $u_1$ that keep (5). They change only products with
  $\Theta$.

## 7. Finite check

    python3 -I -B -W error check_overlap_ward_numbers_dec26.py

The [checker](check_overlap_ward_numbers_dec26.py) works in two-component notation with $a=1$. Its
tables are rational.

* The table of $\mathcal S$ at $h=0$ against the program of the contacts note, for one and two
  labels and for three currents, at random symbols. The commutator (26) on one bilinear.
* Lemma 2: the equations (6) for $I_V,I_\chi,M,\bar M,I',I''$ at random momenta and polarizations,
  for all sets of sources up to the weights in the proof. The invariance in (a), also with one
  $h$. The powers in (b) for bosons, fermions and the gauge condition. The form (c).
* The weights in Lemma 1. (25), and that the source of $\Theta$ in (24) is the symmetric derivative.
* The dimensions and ranks in Lemma 12 and in Theorem 1 (c), the number $101$ after it, and that
  weight zero has one solution.

It does not test an estimate of the packets, a limit, a loop integral, Lemma 3, or Lemma 10.

The program counts 835 checks. It needs numpy and runs for a few minutes.

## 8. Review

Two separate agents of the same model family read this note against its sources, one §§1, 2, 4–6
and the other §3. Neither found a false theorem or lemma.

The first wrote its own programs, with exact arithmetic modulo a prime and with the contacts typed
from the contacts note. They confirm Lemma 2 for all orders in the sources, (a), (b) and (c), (26)
for $|K|\le2$ with the explicit contacts, and all numbers in Lemma 12 and after it. They also give
the kernel in Theorem 1 (c) without the condition of covariance: its projection to $u_0$ still has
dimension one. By hand it confirmed Lemmas 1, 3–5, 10 and 11. It found a wrong citation in
Corollary 1, a claim in §6 without the hypothesis $e=0$, a statement in (c) that was wider than
its proof, an unsupported sentence on the contacts with $\Theta$, and several proofs that were too
short.

The second went through the proofs in the short-distance note and the note on coinciding points
with the changed parameters, and confirmed all exponents in §3. It found one false intermediate
estimate in the proof of Lemma 9, for a bilinear that replaces two currents, two wrong citations,
and several steps that were too short.

All this is repaired above. The repairs were not read again. The theorems of the sources were
taken as given.

In the checker $705$ deliberate changes were made, $689$ of them in the tables. All were caught
except one. It changes the factor of the square of the gauge condition, and the test holds for
each factor. A reading by another model family is asked for.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
