# Every null field acts as a local operator on the sources of the local fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E12.2, E13.2, E15.2 and E16.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **3de0f53185ce0c50abf3d8c98d538fd6850e1707**. Use

* [Field equations](overlap_schedule_field_equations_dec26.md), blob **674823e519b703f01a1f50f78ac91f3258a65b38**,
  here called *FE*,
* [Products §§1–4](overlap_schedule_products_dec26.md), blob **6e9b4c707fe61b3e652d119cd70eb058fc749b41**,
* [Limits §§1, 4](overlap_schedule_limits_dec26.md), blob **6cb1cb6755310124994ad9b99596bf95b2c66336**,
* [Translations §§2–4](overlap_schedule_translations_dec26.md), blob **5f988c639db34254db83b538ce41e709b3d2a66e**,
* [Breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**,
* [Short distance §1, Theorem 3](overlap_schedule_short_distance_dec26.md), blob
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**, here called *Short*,
* [Generation, Corollary 1](overlap_schedule_generation_dec26.md), blob **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**,
* [Symmetry §§1–2](overlap_schedule_symmetry_dec26.md), blob **3d37f7dc1b91786a7556e9a66f32785911267f97**, and for §6
* [Algebra §§3–4](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**,
* [Older fields, Theorem 2](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**.

Some local fields vanish in $\omega_\infty$ beside all separated fields, up to a number. They are the field equations,
the divergences of the conserved currents, and the differences between a derivative of a field and the derivative on
its profile. FE calls them null fields and determines them. At coinciding points they do not vanish. For the
divergence of one supercurrent [PR
966](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/966) by OpenAI Dot shows
what is left. It is a finite sum of completed products in which the colliding fields are replaced by one local field.
[PR 972](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/972) uses this for the
stress tensor. Here it is proved for every null field, and the identities that follow are studied as a whole.

* **Contacts.** Every null field, inserted in a completed product of any local fields with all coincidences, is a
  finite sum of completed products with local fields in the place of the colliding factors (Theorem 1). On the
  generating functional $Z[\eta]$ of all these products it acts as a local first-order operator in the sources $\eta$.
* **There are no others of this kind.** Consider local first-order operators in which each term contains a source. If
  such an operator annihilates $Z$ beside every separated product, it is a combination of those of Theorem 1, with
  coefficients that are local functionals of $\eta$. The operators of Theorem 1 are closed under commutators in this
  sense (Theorem 2).
* **Consistency.** So the order in which several null fields in one product are removed does not matter, and the
  numbers in the identities satisfy the consistency conditions. This does not have to be imposed (Corollary 1).
* **Other products.** A change of the products by finite local terms transforms the operators by conjugation
  (Proposition 1).
* **Charges.** The flux of a conserved current around coinciding fields is a local operator with constant
  coefficients. The operators of the two supercurrents and of the stress tensor obey the
  supersymmetry algebra on all coinciding products, beside every separated product. No hypothesis on the vacuum energy
  is needed (Theorem 3).

The recursion in §§2–3 is that of PR 966, which is in main since PR
[978](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/978) as
[local contacts of one current](np-multi-active-FE18-recursive-contact-rebase-dec27.md). Here it is written for any
null field, with a proof that does not refer to that text.

[PR 981](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/981) by OpenAI Codex
was merged after this note was finished. Its [Contacts](overlap_full_action_contacts_dec26.md) (1)–(2), blob
**8bfeb1bac0f827d795692e19a75b7237e6197959**, contains Theorem 1. Its [Orders](overlap_full_action_orders_dec26.md)
(4)–(5), blob **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**, contains Corollary 1 (c). Its
[Ward](overlap_full_action_ward_dec26.md) (4)–(5), blob **607f2d52319db1f4cb2e03dc23d88e2f89852852**, contains the
algebra of Theorem 3 for zero vacuum energy. Both texts build on the recursion of PR 966 and were otherwise written
independently. So for these statements this note is a second derivation. Theorem 2 with (9) and (10), Proposition 1,
and the algebra without a hypothesis on the vacuum energy are not in PR 981.

The result is conditional on the packets cited and on their
November inputs. It is about gauge-invariant local polynomial fields in the one functional $\omega_\infty$. Spin is
antiperiodic on all four axes. No grade is changed here.

## 1. Statements

**Fields.** Notation is that of Symmetry §1. An element $V=(v_{w,\gamma})$ of $\mathcal V_{\bar w}$ stands for the
field $O(V;f)=\sum O(v_{w,\gamma};\partial^\gamma f)$, $w+|\gamma|\le\bar w$. A completed product with the factor
$O(V;f)$ is the sum of the products with the labels $v_{w,\gamma}$ on $\partial^\gamma f$. $\mathcal N_{\bar w}$ is
the space of the null fields. Since $\omega=\omega_\infty$ is invariant under translations, there is a number $\nu(V)$
with $\omega(O(V;f))=\nu(V)\int f$. By FE, Theorem 1, $V\in\mathcal N_{\bar w}$ means
$$
          \omega(O(V;f)\,W)=\nu(V)\!\int\!f\;\,\omega(W)                                                                                                                   \tag{1}
$$
for all $W$ away from $\operatorname{supp}f$. Here and below $W$ is a product as in Theorem 1 of FE: of local fields,
which can coincide among themselves, and of centered auxiliary observations. *Away from a set* means that all supports
and reads of $W$ have a positive distance from it.

*Normalization.* In FE all components of $V$ are normalized at one level $r$. In Products each label $v\in V_w$ is
normalized at its own level $r_w$. The change is an invertible matrix that does not raise $w+|\gamma|$ and commutes
with the derivatives on the profile, by Symmetry §1. The products $T$ below are those of Products, with the scalars
of Translations (5), for the labels normalized at their own levels.

**Sources.** Choose a basis of each $V_w$. Let $O_i$ be the fields of all these basis vectors and $\Delta_i$ their
dimensions, $\Delta_i\ge3$. Let $\mathcal G$ be a Grassmann algebra with infinitely many generators. A *source* is a
family $\eta=(\eta^i)$ of functions $\eta^i\in C_c^\infty(\mathbb R^4)\otimes\mathcal G$ with the parity of $O_i$, of
which finitely many are not zero. Put $O(\eta)=\sum_iO_i(\eta^i)$. This is even, so no signs occur in
$$
        Z[\eta;W]=\omega\big(T(e^{O(\eta)})\,W\big)=\sum_k\frac1{k!}\,\omega\big(T(O(\eta)^k)\,W\big) ,                                                                    \tag{2}
$$
a formal power series in $\eta$. Its coefficients are the values of all completed products on products of profiles.
These values are bounded by $C^m$ norms (Limits §4), so they determine the values on all smooth functions $h$ of the
positions with compact support. For a vector $X=(X^i)$ of the same kind as $\eta$ let
$(\partial_XF)[\eta]=\frac{\mathrm d}{\mathrm dt}F[\eta+tX]_{t=0}$. $X$ can depend on $\eta$. Let $f$ have the parity of
$V$. Then $O(V;f)=O(\xi_{V,f})$ with $\xi^i_{V,f}=\sum_\gamma v^i_{w,\gamma}\partial^\gamma f$, and
$$
         \omega\big(T(O(V;f)\,e^{O(\eta)})\,W\big)=\partial_{\xi_{V,f}}Z[\eta;W] .                                                                                          \tag{3}
$$

**Local operators.** A *monomial* is a product $c(x)\prod_l\partial^{\beta_l}\eta^{i_l}(x)$ of derivatives of sources at
one point, with a smooth function $c$ with values in $\mathcal G$. It has the *weight*
$\sum_l(|\beta_l|+4-\Delta_{i_l})$. A profile $f$ of an element of $\mathcal V_{\bar w}$ has the weight $4-\bar w$. A
*local vector field* $X$ has as components $X^i[\eta]\,(x)$ formal sums of monomials, with the parity of $\eta^i$. For
each finite set of the $\eta^j$ and each degree there are finitely many monomials in all the $X^i$ together. A *local
number* is $b[\eta]=\int\mathsf b[\eta]\,(x)\,dx$ with an even sum $\mathsf b$ of this kind. Terms of degree zero in
$\eta$ have compact support. We call $\mathfrak D=\partial_X+b$ a *local operator*. It is *proper* if each of its
monomials contains at least one source. It *annihilates* $Z$ if $\mathfrak DZ[\eta;W]=0$ for all $\eta$ and all $W$
away from $\operatorname{supp}\eta$ and from the support of the terms of degree zero.

**Theorem 1.** *For each $V\in\mathcal N_{\bar w}$ there are a local vector field $X_{V,f}$ and a local number
$b_{V,f}$, linear in $f$, such that for all $f,\eta$ and all $W$ away from their supports*
$$
 \boxed{\ \omega\big(T(O(V;f)\,e^{O(\eta)})\,W\big)=\big(\partial_{X_{V,f}}+b_{V,f}\big)\,Z[\eta;W]\ } .                                                                     \tag{4}
$$
*Their monomials contain one derivative of $f$ and have constant coefficients, which do not depend on $f$, $\eta$ and
$W$. $X_{V,f}$ begins with the degree one in $\eta$, and $b_{V,f}$ with the number $\nu(V)\int f$. The monomials of
$X^i_{V,f}$ have weights at most $4-\Delta_i$, and those of $b_{V,f}$ at most four.*

In the notation of products: let $h$ be a function of the positions $x_0$ of $V$ and $x_1,\dots,x_m$ of the fields
$O_1,\dots,O_m$. For $A\subset\{1..m\}$ let $\xi_i=x_i-x_0$, $i\in A$, and $h_{A,\beta}=\partial^\beta_\xi h|_{\xi=0}$,
a function of $x_0$ and of the $x_j$, $j\notin A$. Then (4) says that there are elements $C_{A,\beta}$ and numbers
$s_{A,\beta}$, which depend on $V$ and the $O_i$, $i\in A$, only, with
$$
 \begin{aligned}
  \omega\big(T(V\,O_1\cdots O_m)(h)\,W\big)=\ &\nu(V)\int dx_0\;\omega\big(T(O_1\cdots O_m)(h)\,W\big)\\
       &+\sum_{A\ne\varnothing}\sum_\beta\pm\Big[\omega\big(T(C_{A,\beta}\,O_{A^c})(h_{A,\beta})\,W\big)
                 +s_{A,\beta}\int dx_0\;\omega\big(T(O_{A^c})(h_{A,\beta})\,W\big)\Big],
 \end{aligned}                                                                                                                                                              \tag{5}
$$
$$
       C_{A,\beta}\in\mathcal V_{W_A-|\beta|},\qquad |\beta|\le W_A\ \text{ if }s_{A,\beta}\ne0,\qquad W_A=\bar w+\sum_{i\in A}(\Delta_i-4) .                                \tag{6}
$$
So the sums are finite. $f$ and the sources give $h=f\otimes\prod\eta^{i}$ and
$h_{A,\beta}=f\prod_{i\in A}\partial^{\beta_i}\eta^i$. We put
$$
       \mathfrak D_{V,f}=\partial_{\xi_{V,f}}-\partial_{X_{V,f}}-b_{V,f}\,,\qquad \mathfrak D_{V,f}Z=0 .                                                                     \tag{7}
$$
$f$ can be replaced by any even or odd local functional $F[\eta]\,(x)$ of the parity of $V$, with $F$ on the left of the
derivatives. The operator $\mathfrak D_{V,F[\eta]}$ annihilates $Z$ too, because (4) holds for each $f$ and is linear
in it.

**Theorem 2.** *(a) Let a proper local operator $\mathfrak D$ annihilate $Z$. Then there are null fields $V_a$ and local
functionals $F^a[\eta]$ of degree at least one, finitely many for each degree and each finite set of sources, with*
$$
            \mathfrak D=\sum_a\mathfrak D_{V_a,F^a[\eta]} .                                                                                                                  \tag{8}
$$
*If the monomials of $X^i$ have weights at most $4-\Delta_i$ and those of $b$ at most four, then one can choose
$V_a\in\mathcal N_{\bar w_a}$ and $F^a$ with weights at most $4-\bar w_a$.*

*The same holds if $\mathfrak D$ depends linearly on further arbitrary profiles $f,f',\dots$ and annihilates $Z$ for
all of them. They count as sources, and the $F^a$ are linear in them.*

*(b) The proper local operators that annihilate $Z$ are closed under commutators. For null fields $V,V'$ there are null
fields $V_a$ and local functionals $F^a$, bilinear in $f,f'$, with*
$$
 \boxed{\ [\mathfrak D_{V,f},\mathfrak D_{V',f'}]=\sum_a\mathfrak D_{V_a,F^a[\eta;f,f']}\ } .                                                                               \tag{9}
$$

**Corollary 1 (consistency).** *(a) The operators in Theorem 1 are unique up to terms (8) with $F^a$ of degree at
least one.*

*(b) Let $\mathfrak d_{V,f}=\partial_{\xi_{V,f}}-\partial_{X_{V,f}}$. The numbers obey*
$$
          \mathfrak d_{V,f}\,b_{V',f'}-\mathfrak d_{V',f'}\,b_{V,f}=\sum_ab_{V_a,F^a[\eta;f,f']} .                                                                            \tag{10}
$$
*(c) For null fields $V_1,\dots,V_n$ the product $\omega(T(O(V_1;f_1)\cdots O(V_n;f_n)e^{O(\eta)})W)$ is a finite sum of
products without null factors, obtained by using (4) $n$ times. The value does not depend on the order. In the lowest
degree this says that the contact of $V$ with $V'$ and that of $V'$ with $V$ differ by a null field:*
$$
           \partial_{\xi_{V',f'}}X_{V,f}[0]-\partial_{\xi_{V,f}}X_{V',f'}[0]=\sum_a\xi_{V_a,F^a[0;f,f']} .                                                                    \tag{11}
$$

**Proposition 1 (other products).** *Let $Y$ be a local vector field and $r$ a local number with constant
coefficients, $Y$ of degree at least two and $r$ of degree at least one, with weights at most $4-\Delta_i$ in $Y^i$
and at most four in $r$. Put $\Phi[\eta]=\eta+Y[\eta]$ and $Z'[\eta;W]=e^{r[\eta]}Z[\Phi[\eta];W]$. These are the
values of completed products $T'$ with the same separated values up to a number for each field. The null fields are
the same, and for $Z'$ one can take*
$$
     \mathfrak D'_{V,f}=e^{r}\,\Phi^*\,\mathfrak D_{V,f}\,(\Phi^*)^{-1}e^{-r},\qquad(\Phi^*G)[\eta]=G[\Phi[\eta]] .                                               \tag{12}
$$
*These operators have the form (7) with the weights of Theorem 1. The functionals $F^a$ in (9) become $F^a\circ\Phi$.*

## 2. Contact insertions at the cutoff

**The null spaces at the cutoff.** FE, Theorem 1, says that the iterated limit points of the spaces $\mathcal N_{d,N}$
are $\mathcal N_{\bar w}$, and all these spaces have the same dimension $\nu$. So for $d\ge d_0$ the limit for
$N\to\infty$ exists. Indeed there are finitely many pairs $(g,W)$ for which the connected values of $O(\cdot\,;g)$
with $W$ in $\omega_\infty$ have $\mathcal N_{\bar w}$ as their joint kernel. For $d\ge d_0$ the kernel for the same
pairs in $\omega_d$ has at most the dimension $\nu$. It contains each limit point of $\mathcal N_{d,N}$ for
$N\to\infty$, by the proof there. So there is one limit point $\mathcal N_d$, and $\mathcal N_{d,N}\to\mathcal N_d$
and $\mathcal N_d\to\mathcal N_{\bar w}$. If $\mathcal U$ is a complement of $\mathcal N_{\bar w}$, then for
$d\ge d_0$ and $N\ge N_0(d)$ it is a complement of $\mathcal N_{d,N}$, with bounds of the two projections that do not
depend on $d$ and $N$.

**The equation at the cutoff.** Let $V\in\mathcal N_{\bar w}$, and let $V_N\in\mathcal N_{d,N}$ be the projection of
$V$ along $\mathcal U$. It converges for $N\to\infty$, and its limit tends to $V$ for $d\to\infty$. Let $T_N$ be the
products at the cutoff $N$ and the period $d$. By FE (18), with $h=f\otimes\Phi$,
$$
 \begin{aligned}
  \omega_{d,N}\big(T_N(V_NO_1\cdots O_m)(h)W\big)=\ &\omega_{d,N}\big(\delta^{V_N}_f[T_N(O_1\cdots O_m)(\Phi)]W\big)+\mathsf n_N(V_N;f)\,\omega_{d,N}\big(T_N(O_1\cdots O_m)(\Phi)W\big)\\
        &+\sum_{A\ne\varnothing}\pm\,\omega_{d,N}\big(c_N(V_N;O_A)\,T_N(O_{A^c})(h)W\big)+O(a_N^{1/20}) .
 \end{aligned}                                                                                                                                                              \tag{13}
$$
Its proof uses of the label $V_N$ only (18a) there and the bound of the weights in it. Both hold for each component of
$V_N$, so (13) holds with the normalization of §1. At the cutoff the change of the normalization is
$(a_{r_w}/a_r)^4\mathcal L_{r,r_w}$, which depends on $N$ and $d$. It converges on the subsequence of Short §1, on
which all $\mathcal L_{q,r}$ converge. The left side converges, and so does $\mathsf n_N(V_N;f)\to\nu(V)\int f$. The
sum of the first and the last term on the right converges, but the terms with one set $A$ need not converge. We bring
them to a form in which they do.

All bounds below are bounds by $C^m$ norms of the profiles. So they hold for smooth functions $h$ of all positions, by
the Fourier series in Limits §4. $\epsilon>0$ is arbitrarily small, and it can change from line to line, finitely
often. $C$ can depend on $d$, on the fields, $h$ and $W$.

**Definition.** Let $A$ be a set of labels. A *contact insertion* $K$ on $A$ is a sum over the sites $o$ of the level
$N$ of gauge-invariant polynomials in letters, clovers and derivatives in the links near $o$, with kernels that have
the chain expansions of FE, Lemma 2 (a), and are rooted at $o$. It is linear in the derivatives of $h$, which are read
at values of $x_0$ and $x_i$, $i\in A$, near $o$. The other $x_j$ are free. Apart from numbers, it is covariant under
the translations of the level $N$, with the signs of the spin. It has the *weight* $u$ if the following holds.

* The part with $\partial^\kappa h$ has at the level $N$ an array and a number at each site of size at most
  $C_\epsilon M_{0,N}^{u-|\kappa|-4+\epsilon}$, for each $\epsilon>0$.
* In addition there can be *local numbers*, that is a sum over sites $z$ of numbers times $\partial^\kappa h$ with all
  arguments of $A$ and $x_0$ equal to $z$, $|\kappa|\le u$. These numbers need not be bounded. There are none if
  $u<0$.

By FE, Lemma 2 (a), and Breaking, Lemma 1, such an insertion is admissible for Columns and Products with one
occurrence. They treat a finite stencil at the root of a chain. A stencil at the other end of a chain, or with one
more derivative in a link, is treated in the same way: the radius and the number of factors are fixed.

**Lemma 1.** *Let $R=a_r^4\sum_i\alpha_i\mathcal R_i$ be a combination of the rows of one basis in FE, Lemma 3, for the
top weight $u$, with $|\alpha|\le C_\epsilon M_{0,N}^{u-4+\epsilon}$. Then*
$$
       \omega_{d,N}\big(R\;T_N(O_B)(h)\,W\big)=\sum_{\varnothing\ne U\subset B}\pm\,\omega_{d,N}\big(K_U\,T_N(O_{B\setminus U})(h)\,W\big)+O\big(e^{-c/a_N}a_N^{-C}\big)              \tag{14}
$$
*with contact insertions $K_U$ on $U$ of the weight $u+\sum_U(\Delta_i-4)$. They depend on $R$ and $O_U$ only. The
insertion $c_N(V_N;O_A)$ in (13) is a contact insertion of the weight $W_A$.*

*Proof.* Use sources. Then $T_N(e^{O(\eta)})=e^{\mathsf d+S}$ with the exponent $S$ of Products §4 and the number
$\mathsf d$ of Translations (5), and $S$ is even. The row $R$ satisfies the exact equation (17) of FE. The operator
$\delta$ in (16) there is a sum of terms with one derivative $\partial_j$ or one link derivative, and of terms
$B_{lm}\partial_l\partial_m$. So $\delta e^{\mathsf d+S}=K\,e^{\mathsf d+S}$, where $K$ is $\delta S$ plus the terms
$B_{lm}(\partial_lS)(\partial_mS)$. The terms with a derivative of $W$ are exponentially small, by FE, Lemma 2 (b).
Let $S_I$ be the part of $S$ with the labels $I$. It is a sum over sites of the stencils $\mathcal D_N[v_N(I)]$,
which are gauge-invariant local polynomials with coefficients at most $C_\epsilon M_{0,N}^{w_I-4+\epsilon}$,
$w_I-4=\sum_I(\Delta_i-4)$, by Products (4), (6). In normalized letters and links a derivative of a stencil and the
factors in (16) of FE cost powers of $C_{J_N}$ and $t_N^{-1}$, that is $M_{0,N}^\epsilon$. In $\delta S_I$ the row at
$o$ and the stencil at $o'$ are joined by a kernel. In the products of two first derivatives the kernels join both
stencils to $o$. So there is one sum over a root. The sizes multiply, and
$$
          (u-4)+(w_I-4)+(w_{I'}-4)=u+\sum_{I\sqcup I'}(\Delta_i-4)-4 .
$$
The contraction of the color of the letter makes the result gauge invariant. All kernels and stencils are covariant
under translations of the level $N$, by Products §2, *Exactness*. The numbers in $S$ and $\mathsf d$ are not
differentiated, so $K_U$ has no local numbers. This gives (14). The bound for $c_N(V_N;O_A)$ is FE, Theorem 2: it is a
sum of a number and of fields of weight $w'$ with $n'$ derivatives on the profiles, $w'+n'\le W_A$. Their coefficients
are at most $C_\epsilon M_{0,N}^{W_A-n'-4+\epsilon}$ in units per site, by (17) of Breaking at $s=N$ and Products (6).
The number is local, of order at most $W_A$, by (8) of Products and §2 of Translations. $\square$

**One variable.** Let now $K$ be a contact insertion of the weight $u$ that reads a function $g(x_0)$ of one position
and its derivatives. In the norm of profiles in units of $a_N$ its array has the size
$C_\epsilon M_{0,N}^{u-4+\epsilon}$. Let $w_0\in\{3,\frac72\}$ be the lowest dimension in the parity of $K$.

*Parity and weight.* The dimensions of odd fields are in $\mathbb Z+\frac12$ and those of even fields are in
$\mathbb Z$. So $2W_A$ is odd exactly if $V$ and $O_A$ have an odd number of odd labels together, that is if the
insertion is odd. The weights of the insertions below arise from the $W_A$ by adding $\Delta_i-4$ for each new label
$i$ and by subtracting orders of derivatives. So for each of them $u-w_0$ is an integer, with the $w_0$ of its own
parity. The dimensions that are allowed for the parity of $K$ are in $w_0+\mathbb Z$, and the next one above $u$ is at
least $u+1$. If $u<w_0$, then $u\le w_0-1$. This is why the gaps below are one and not one half. Let $\mathcal V_u$ be
the space for this parity. It is zero if $u<w_0$. Let $\mathcal U_u$ be a fixed
complement of $\mathcal N_u$ in $\mathcal V_u$.

*Where the profile is read.* In FE the profile of a row at the bare site $o'$ is read at $o'$ and next to it. In a
contact insertion with the root $o'$ it is read at points $y$ that a chain of $n$ steps can reach, with
$|y-a_No'|\le C(1+n)a_N$. If $o$ is the ancestor of $o'$ at the level $s$, then
$$
             \frac{|y-a_so|}{a_s}\le C+C\,(1+n)\,M_{s,N}^{-1}\le C\,(1+n) .                                                                                                 \tag{14a}
$$
So in the units $a_s$ of FE a monomial of order $k$ of the profile, and a Taylor remainder of order $k$, cost at most a
further factor $C_k(1+n)^k$. The kernels of the chain give $Ce^{-cn}$, and
$\sum_n(1+n)^{C_j}e^{-cn/2}\le C_j'$ for the finitely many orders that occur at one index $j$. We keep $e^{cn/2}$ in
the norm of the part of $K$ with chains of $n$ steps, for each $n$, and sum over $n$ at the end. The labels are not
changed by this: the shift acts on the profile only, and (14a) improves with decreasing $s$. With this the steps (8),
(9) of FE hold for contact insertions, with other constants $C_j$ that are fixed before $L(j)$.

**Lemma 2 (beside separated fields).** *Let $d\ge d_0$ and $N\ge N_0(d)$. There is an exact identity of insertions*
$$
                 K(g)=O_N(c_N;g)+R_N(g)+E_N(g)+\sigma_N(g)                                                                                                                  \tag{15}
$$
*with $c_N\in\mathcal U_u$, a combination $R_N$ of rows as in Lemma 1 with
$|\alpha|\le C_\epsilon(1+|c_N|)M_{0,N}^{u-4+\epsilon}$, an insertion $E_N$ without scalar whose arrays obey*
$$
        |E_{N,s}|\le C_\epsilon(1+|c_N|)\,M_{0,s}^{u-4+\epsilon}\,\omega_s,\qquad\omega_s=M_{s,N}^{-1/20}\qquad(s\le N),                                                      \tag{16}
$$
*and a number $\sigma_N(g)$. Suppose that $\omega_{d,N}(K(g)W)$ converges for all $g$ and all $W$ away from
$\operatorname{supp}g$, first for $N\to\infty$ and then for $d\to\infty$. Then $c_N$ and $\sigma_N(g)$ converge in the
same sense. For $c_N$ it is enough that this holds for $W=1$ and for finitely many pairs $(g_i,W_i)$ that depend on
$u$ only. If $u<0$, then $\sigma_N(g)\to0$.*

*Proof.* *The identity.* Let $u\ge w_0$. Take the readings of $K$ through the total weight $u$ and run them down, as in
(8), (9) of FE. The only change is the factor $C_\epsilon M_{0,N}^{u-4+\epsilon}$. The readings are the same at all
roots, since $K$ is covariant. So there is one $c'\in\mathcal V_u$ such that the array of $K$ is that of
$O_N(c';\cdot)$ plus an array that is at the level $s$ at most
$$
      C_\epsilon M_{0,N}^{u-4+\epsilon}M_{s,N}^{-(u-3)+\epsilon}\le C_\epsilon M_{0,s}^{u-4+\epsilon}M_{s,N}^{-1+2\epsilon} .
$$
Here $\mathcal L_{N,r}c'$ is at most $C_\epsilon M_{0,N}^{u-4+\epsilon}$, but $c'$ itself can be large. As shown
above, $\mathcal V_u=\mathcal U_u\oplus\mathcal N_{d,N}$ with bounds that do not depend on $N\ge N_0(d)$ and
$d\ge d_0$. Write $c'=c_N+n_N$. By (7) of FE $|\mathcal L_{N,r}n_N|\le C_\epsilon(1+|c_N|)M_{0,N}^{u-4+\epsilon}$. So
the coefficients $\alpha$ of $\mathcal L_{N,r}n_N$ in the basis of (12) there have the stated bound, by Lemma 3 and
(10) of FE. It is important that $n_N$ need not be bounded. (13) of FE writes $O_N(n_N;g)$ as the row $R_N$ minus an
insertion with the bound (14) there, that is (16), and a number. All numbers are collected in $\sigma_N$. For
$u=3,\frac72$ there are no null fields, by Theorem 3 of Short, and no rows.

Let $u<w_0$. Then $u\le w_0-1$. Put $c_N=0$, $R_N=0$. An array
without scalar has no reading below $w_0$. So its size grows at most by $C_jL^{4-w_0}$ in one step, and at the level
$s$ it is at most
$$
      C_\epsilon M_{0,N}^{u-4+\epsilon}M_{s,N}^{4-w_0+\epsilon}=C_\epsilon M_{0,s}^{u-4+\epsilon}M_{s,N}^{u-w_0+2\epsilon} .
$$
This is (16). $\sigma_N(g)$ is the sum of the local numbers and of the scalars that are extracted at the levels
$s\le N$, with those of the first kind in $K$ itself. The one at the level $s$ is a sum over at most $CM_{0,s}^4$
blocks. Scalars occur for even $K$ only. If $u<0$, then $u\le-1$, there are no local numbers, and the sum is at most
$C\sum_{s\le N}M_{0,s}^{u+\epsilon}M_{s,N}^{-1/20}\to0$.

*Convergence.* Beside $W$ the row $R_N$ is exponentially small, by (6) of FE, since $\alpha$ is at most a power of
$a_N^{-1}$ times $1+|c_N|$. $E_N$ contributes at most $C(1+|c_N|)a_N^{1/20}$, as in (14a) of FE, also for $W=1$. So
$$
  \omega_{d,N}(K(g)W)-\omega_{d,N}(K(g))\,\omega_{d,N}(W)=\omega_{d,N}(O_N(c_N;g)W)-\omega_{d,N}(O_N(c_N;g))\,\omega_{d,N}(W)+O\big((1+|c_N|)a_N^{1/20}\big) .                   \tag{17}
$$
There are finitely many pairs $(g_i,W_i)$ for which the connected values in $\omega_\infty$ are together injective on
$\mathcal U_u$. This is then true with a uniform constant in $\omega_{d,N}$ for $d\ge d_0$, $N\ge N_0(d)$. So (17)
bounds $|c_N|$, and then it shows that $c_N$ converges. (15) for $W=1$ gives the convergence of $\sigma_N(g)$.
$\square$

**Lemma 3 (beside coinciding fields).** *Let $K$ be as in Lemma 2 with bounded $c_N$. Let $B$ be a set of labels that
do not occur in $K$, and let $h$ be a function of $x_0$ and of the $x_j$, $j\in B$. Then*
$$
 \begin{aligned}
  \omega_{d,N}\big(K\,T_N(O_B)(h)W\big)=\ &\omega_{d,N}\big(T_N(O(c_N)O_B)(h)W\big)+\omega_{d,N}\big(T_N(O_B)(\sigma_N(h))W\big)\\
        &+\sum_{\varnothing\ne U\subset B}\pm\,\omega_{d,N}\big(K_U\,T_N(O_{B\setminus U})(h)\,W\big)+O(a_N^{1/20}) .
 \end{aligned}                                                                                                                                                              \tag{18}
$$
*$\sigma_N(h)$ is the number $\sigma_N$ applied to $h$ in the variable $x_0$. $K_U$ is a contact insertion on $U$ of the
weight $u+\sum_U(\Delta_i-4)$, which depends on $K$ and $O_U$ only.*

*Proof.* (15) is an identity of insertions. So each term can be multiplied by $T_N(O_B)$.

* $O_N(c_N)\,T_N(O_B)$ is the product $T_N(O(c_N)O_B)$ minus its counterterms, by (18a) of FE. The counterterms with
  the labels $U$ have the weight $u+\sum_U(\Delta_i-4)$, by Products (4), (6), (8) and §2 of Translations.
* For $R_N$ use the exact equation once more, that is Lemma 1. FE (18) cannot be used here. Its error is relative to
  $n_N$, which can be large.
* For $E_N$ use Theorem 3 of Breaking, with $E_N$ in the place of the breaking, as in the proof of Theorem 2 of FE. Its
  proof uses that $E_N$ is a raw insertion with one occurrence and without scalar, and a bound of the form (16). The
  subtractions are made through the weight $w_U=u+\sum_U(\Delta_i-4)$. The scalars that are subtracted are of the form
  (8) of Products, that is local numbers of order at most $w_U$, and there are none if $w_U<0$. If $w_U$ is less than
  the lowest dimension, no fields are subtracted, as in Products (4). The linear multiplier on arrays without readings
  is at most $C_jL^{-1}$ in the units $M_{0,s}^{w_U-4}$ in both cases, since $w_U$ and the dimensions in the parity of
  the contact differ by integers. This gives the contacts with the weight $w_U$
  and the error $O(a_N^{1/20})$. $E_N$ is covariant, since $K$, $O_N(c_N)$ and $R_N$ are. So by the induction in
  Products §2 the coefficients of its contacts are the same at all sites.
* The number $\sigma_N$ is applied to $h$. The result is a smooth function of the other positions. $\square$

**Several variables.** Let $K$ be a contact insertion on $A$ of the weight $u$. Expand $h$ in the variables
$\xi_i=x_i-x_0$, $i\in A$, around zero through the order $p\ge u$. On a chain of $n$ steps $|\xi|\le C(1+n)a_N$, and
the chain costs $e^{-cn}$. This gives
$$
          K(h)=\sum_{|\beta|\le p}K^\beta(h_{A,\beta})+K^{>p}(h) ,                                                                                                          \tag{19}
$$
where $K^\beta$ is a contact insertion of the weight $u-|\beta|$ in the variable $x_0$. It is covariant, since $\xi$
is a difference of positions. Indeed a factor $\xi^\beta$ is at most $C(1+n)^{|\beta|}a_N^{|\beta|}$, and
$\sum_n(1+n)^{|\beta|}e^{-cn}\le C_\beta$. Derivatives of $h$ that occur in $K$ are written in the variables
$x_0,\xi$. Those in $\xi$ change $\beta$, and those in $x_0$ act on the profile $h_{A,\beta}$. A local number of order
at most $u$ in $h$ belongs to $\xi=0$. So it gives local numbers of order at most $u-|\beta|$ on $h_{A,\beta}$, none
for $|\beta|>u$, and none in $K^{>p}$. The Taylor remainder of $h$ and of its derivatives of order $\kappa$ is at most
$C_h|\xi|^{p+1-|\kappa|}$ for all $\xi$, also for large ones. So $K^{>p}$ has the additional factor
$C_pa_N^{p+1-\kappa_0}$, where $\kappa_0$ is the highest order of a derivative in $K$, which depends on the fields
only. In a product with fields and $W$ the absolute values of microscopic words cost a power $a_N^{-C'}$, where $C'$
depends on the fields and $W$ and not on $p$, as in the proof of FE, Lemma 2 (b). So the last term is $O(a_N)$ if $p$
is large enough for these fields and this $W$.

## 3. Proof of Theorem 1

**The recursion.** Fix the list $O_1,\dots,O_m$ and $W$. Let $p$ in (19) be large enough for these fields beside this
$W$, beside $W=1$, and beside the finitely many $W_i$ in Lemma 2 for all weights $W_A-|\beta|$ that are at least
three. Let $K^0(A)$ be the sum of the contact insertions on $A$ that come from the first and the last term in (13). By
Lemma 1 it has the weight $W_A$. Define $K(A)$ by induction on $|A|$:
$$
        K(A)=K^0(A)+\sum_{\varnothing\ne B\subsetneq A}\ \sum_\beta\pm\,\big(K(B)^\beta\big)_{A\setminus B} .                                                                 \tag{20}
$$
Here $K(B)^\beta$ is the insertion in (19) and $(\cdot)_U$ is the insertion $K_U$ of Lemma 3. The weight of the term is
$W_B-|\beta|+\sum_{A\setminus B}(\Delta_i-4)=W_A-|\beta|$, and it is applied to $h_{B,\beta}$, which has the
$|\beta|$ derivatives of $h$. So $K(A)$ is a contact insertion of the weight $W_A$, also for its local numbers. It
depends on $V_N$, $O_A$ and $p$ only. The terms with $|\beta|>W_B$ in (20) are finitely many, for the fixed $p$. They
are zero for $|\beta|>W_A$, as shown next, and the last term in (19) is paid by the bound for microscopic words. So
only finitely many weights, with a bound that depends on the fields only, produce contacts.

The number of its letters and the orders of the derivatives in it are bounded by the fields, and do not grow with $p$.
This is used after (19). It is shown by induction on $|A|$. If $W_B-|\beta|\ge w_0$, then $|\beta|\le W_B-w_0$. If
$W_B-|\beta|<w_0$, then $c_N=0$ and $R_N=0$ in (15) for $K(B)^\beta$. So the contacts come from $E_N$ only. They are
fields and local numbers whose dimension and number of derivatives together are at most $W_A-|\beta|$. So they are
zero for $|\beta|>W_A$.

**Claim.** *For each $A\ne\varnothing$ and each $\beta$ the vectors $c_N(A,\beta)\in\mathcal U_{W_A-|\beta|}$ and the
numbers $\sigma_N(A,\beta)$ of $K(A)^\beta$ in Lemma 2 converge, first for $N\to\infty$ and then for $d\to\infty$. The
limit of $\sigma_N(A,\beta)(g)$ is $s_{A,\beta}\int g$, and it is zero for $|\beta|>W_A$.*

*Proof.* Induction on $|A|$. Let the claim hold for all proper nonempty subsets of $A$. Use (13) for the list $A$, and
then (18) and (19) for all $K(B)$, $B\subsetneq A$, in the order of increasing $|B|$. The contacts that are left over
in (18) are added to the insertions on larger sets, as in (20). So
$$
 \begin{aligned}
  \omega_{d,N}&\big(T_N(V_NO_A)(h)W\big)-\mathsf n_N(V_N;\cdot)\,\omega_{d,N}\big(T_N(O_A)(h)W\big)=\omega_{d,N}\big(K(A)(h)W\big)+O(a_N^{1/20})\\
    &+\sum_{\varnothing\ne B\subsetneq A}\sum_\beta\pm\Big[\omega_{d,N}\big(T_N(O(c_N(B,\beta))\,O_{A\setminus B})(h_{B,\beta})W\big)+\omega_{d,N}\big(T_N(O_{A\setminus B})(\sigma_N(B,\beta)(h_{B,\beta}))W\big)\Big] .
 \end{aligned}                                                                                                                                                              \tag{21}
$$
The left side converges by FE, Theorem 2. The sum converges by the hypothesis of the induction, since products are
linear in each label with bounds that are uniform in $N\ge N_0(d)$, and converge by Limits §4 and Translations §3. The
functionals $\sigma_N(B,\beta)$ are continuous and converge on each function. By the uniform boundedness principle
they are bounded in one $C^m$ norm, and they converge uniformly on bounded sets of a stronger norm. The same holds for
the limits when $d\to\infty$. Hence $\omega_{d,N}(K(A)(h)W')$ converges for each $h$ and each of the products $W'$ in
the choice of $p$. Take $h=g(x_0)\,\xi^\beta\chi(\xi)/\beta!$ with $\chi=1$ near zero. Then
$h_{A,\beta'}=\delta_{\beta\beta'}\,g$. By (19) $\omega_{d,N}(K(A)^\beta(g)W')$ converges for each $\beta$. So Lemma 2
applies. The limit of $\sigma_N(A,\beta)$ is a linear functional of $g$. In the limit of (21) for $W=1$ all other
terms are invariant under translations. So it is a multiple of $\int g$. For $|\beta|>W_A$ it is zero by Lemma 2.
$\square$

**The end of the proof.** Let $C_{A,\beta}$ be the limits of $c_N(A,\beta)$. Take (21) for the whole list, and insert
(15) for $K(A)$ beside $W$. In the limit this is (5), (6). The terms with $|\beta|>W_A$ vanish in the limit, because
$\mathcal U_{W_A-|\beta|}=0$. The coefficients do not depend on $W$, on the other fields and on $p$: by induction on
$|A|$ the limit of (21) for the list $A$ alone determines the values of $O(C_{A,\beta};g)$ and of $s_{A,\beta}$ beside
the $W_i$ and $W=1$, and an element of $\mathcal U_{W_A-|\beta|}$ is determined by them. So they depend on $V$ and
$O_A$ only, and they are multilinear. In sources (5) is (4) with
$$
     X^i_{V,f}[\eta]=\sum_{A,\beta,\gamma}C^{\,i}_{A,\beta;\gamma}\;\partial^\gamma\Big(f\prod_{l\in A}\partial^{\beta_l}\eta^{i_l}\Big),\qquad
     b_{V,f}[\eta]=\nu(V)\!\int\!f+\sum_{A,\beta}s_{A,\beta}\int f\prod_{l\in A}\partial^{\beta_l}\eta^{i_l} ,                                                                  \tag{22}
$$
where $C^{\,i}_{A,\beta;\gamma}$ is the coefficient of $O_i$ on $\partial^\gamma$, with the factorials for equal labels
and the signs of odd sources. The weight of a monomial in $X^i$ is
$|\gamma|+|\beta|+(4-\bar w)+\sum_A(4-\Delta_{i_l})\le4-\Delta_i$ by (6), and the same with $\Delta_i=0$ and
$\gamma=0$ for $b$. $V\mapsto(X_V,b_V)$ can be chosen linear, by the choice of a basis of $\mathcal N_{\bar w}$.
$\square$

*Remark.* The order of the steps is that of PR 966. The coefficient on $A$ is needed only beside separated fields, and
only after all smaller contacts have been completed. No limit at separated points is used at a coincidence, and no
statement is made on the limit of the first and the last term in (13) alone. No further subsequence is needed.

## 4. Proof of Theorem 2 and Corollary 1

**Smoothness.** Let $W$ be a product of local fields, and let $U$ be open and away from $W$. Then
$\omega(O(v;f)W)=\int S_v(x)f(x)dx$ for $\operatorname{supp}f\subset U$ with a smooth function $S_v$. Indeed the left
side is a distribution of finite order. By the invariance under translations its derivatives are values with
derivatives on the profiles of $W$, so they are of the same order. A distribution whose derivatives all have a common
finite order is a smooth function.

**(a)** Let $\mathfrak D=\partial_X+b$ be proper and annihilate $Z$, and let $k\ge1$ be the lowest degree that occurs
in it, with the parts $X_k$, $b_k$. If there are further profiles $f,f',\dots$, let them be among the sources $\eta_l$
below. The operator contains no derivatives with respect to them. The degree counts all sources, also the further
profiles. In $\mathfrak DZ[\eta;W]=0$ the terms of degree $k$ are
$$
               \omega\big(O(X_k[\eta])\,W\big)+b_k[\eta]\,\omega(W)=0 .                                                                                                      \tag{23}
$$
It is enough to consider the part that is linear in each of $k$ sources $\eta_1,\dots,\eta_k$ of
fixed labels. Take sources that are ordinary functions for the even labels, and ordinary functions times different
generators of $\mathcal G$ for the odd ones. Let these generators not occur in the coefficients $c(x)$, and expand the
coefficients in the basis of $\mathcal G$. So $c$ is an ordinary function in the following. By the Leibniz rule each
monomial $c\,\partial^{\beta_1}\eta_1\cdots\partial^{\beta_k}\eta_k$ is in a unique way a sum of terms
$\partial^\gamma(a\,\eta_1\partial^{\beta'_2}\eta_2\cdots\partial^{\beta'_k}\eta_k)$ with smooth $a$. So
$$
        X_k^i[\eta]=\sum_\beta\sum_\gamma\partial^\gamma\big(a^i_{\beta\gamma}\,h_\beta\big),\qquad b_k[\eta]=\sum_\beta\int a_\beta h_\beta,\qquad
        h_\beta=\eta_1\,\partial^{\beta_2}\eta_2\cdots\partial^{\beta_k}\eta_k .                                                                                             \tag{24}
$$
(23) is multilinear and continuous in the $\eta_l$. So it holds for all smooth functions $h(x_1,\dots,x_k)$ in the
place of $\eta_1\otimes\cdots\otimes\eta_k$ with $h_\beta=\partial^\beta_{x_2\cdots x_k}h$ on the diagonal. As in §3
there is for each $\beta$ and each $g$ an $h$ with $h_{\beta'}=\delta_{\beta\beta'}g$. So for each $\beta$ and all $g$
$$
      \int\Big(\sum_{i,\gamma}(-1)^{|\gamma|}\,\partial^\gamma S_{v_i}(x)\,a^i_{\beta\gamma}(x)+a_\beta(x)\,\omega(W)\Big)g(x)\,dx=0 .
$$
The bracket is zero for each $x$ away from $W$. Fix $x$ and use translations of $W$. This says that the element
$V_\beta(x)$ with the constant components $a^i_{\beta\gamma}(x)$ satisfies (1) with $\nu=-a_\beta(x)$ for all products
$W$ of local fields. So $V_\beta(x)$ is null, by FE, Theorem 1. Let $\bar w_\beta$ be the smallest dimension with
$V_\beta(x)\in\mathcal V_{\bar w_\beta}$ for all $x$. With a basis $V_a$ of $\mathcal N_{\bar w_\beta}$ one has
$V_\beta(x)=\sum_aq^a_\beta(x)V_a$ with smooth functions $q^a_\beta$. Let $a$ run over the bases for all $\bar w$ that
occur, and put $F^a_k=\sum q^a_\beta h_\beta$, with the sum over the $\beta$ with $\bar w_\beta=\bar w_a$. Then
$X_k=\sum_a\xi_{V_a,F^a_k}$ and $b_k=-\sum_a\nu(V_a)\int F^a_k$. These are the lowest parts of
$\sum_a\mathfrak D_{V_a,F^a_k}$. The difference $\mathfrak D-\sum_a\mathfrak D_{V_a,F_k^a}$ is proper, annihilates $Z$
and has a lowest degree more than $k$. Induction on $k$ gives (8). For fixed sources each degree is reached after
finitely many steps.

*Weights.* If the weights in $X^i$ are at most $4-\Delta_i$, then $a^i_{\beta\gamma}\ne0$ only for
$\Delta_i+|\gamma|\le4-\operatorname{wt}(h_\beta)$. So $V_\beta(x)$ is in $\mathcal N_{\bar w}$ with
$\bar w=4-\operatorname{wt}(h_\beta)$, and the monomials of $F^a$ have the weight $4-\bar w$. By Theorem 1 the
operators that are subtracted have the same bounds. If $4-\operatorname{wt}(h_\beta)$ is less than the lowest
dimension, then $V_\beta(x)=0$, and $a_\beta=0$ by (1).

*Terms without a source.* The argument needs the arbitrary function $g$, which comes from a source. For a term
$\partial_\xi$ with fixed profiles $\xi$ the condition is only that $O(\xi)$ is a number beside all $W$, for this
$\xi$. It is not shown here that $\xi$ is then a combination of the $\xi_{V,f}$, and (1) alone does not imply it. This
case is not used.

**(b)** Let $\mathfrak D=\partial_X+b$ and $\mathfrak D'=\partial_{X'}+b'$ be two operators that annihilate $Z$, each
of them proper or of the form $\mathfrak D_{V,f}$. Let $W$ be away from all supports, also those of $f$ and $f'$.
$\mathfrak D'Z[\eta;W]$ is zero for all sources in a neighborhood, in the sense of formal power series, with supports
away from $W$. The supports of $X[\eta]$ are away from $W$ too. So $\mathfrak D\mathfrak D'Z=0$, and
$$
     [\mathfrak D,\mathfrak D']=\partial_{[X,X']}+\partial_Xb'-\partial_{X'}b,\qquad [X,X']=\partial_XX'-\partial_{X'}X                                                          \tag{25}
$$
annihilates $Z$. It is a local operator: a derivative of a monomial in the direction of a local vector field is a sum of
monomials, and the weights do not increase, since $X^i$ replaces $\eta^i$ and has at most its weight. If both
operators are proper, so is (25), and (a) applies. For $\mathfrak D_{V,f}$, $\mathfrak D_{V',f'}$ the operator (25) is
bilinear in $f$ and $f'$ with constant coefficients. So each monomial contains the two arbitrary profiles $f$ and
$f'$, and (a) applies with $f,f'$ as further sources. This gives $F^a$ that are bilinear in $f,f'$ with constant
coefficients, and the weights of $f,f'$ are counted. $\square$

**Corollary 1.** (a) The difference of two choices is a proper local operator that annihilates $Z$ for all $f$. So (a)
of the theorem applies, with $f$ as one more source. (b) is the part without derivative of (9), by (25). (c) The first
statement is (4), used for the family of sources $\eta+\sum_jt_j\xi_{V_j,f_j}$. The left side is
$\prod_j\partial_{\xi_{V_j,f_j}}Z$, which does not depend on the order. (11) is the part of (9) of degree zero that is
a vector field. $\square$

**Proposition 1.** The products $T'$ have at separated points the values of $T$ up to a number for each field, because
the monomials of $Y$ and those of $r$ of degree at least two vanish for sources with disjoint supports. So the null
fields are the same. The operator (12) annihilates $Z'$. One has $\Phi^*\partial_X(\Phi^*)^{-1}=\partial_{X'}$ with
$(1+\partial Y)X'=X\circ\Phi$. This has a solution as a formal sum of monomials, since $\partial Y$ raises the degree.
By the condition on $Y$ the substitution $\eta\to\Phi[\eta]$ and the derivatives of $Y$ and $r$ do not raise weights.
So (12) is a local operator with the weights of Theorem 1. Its part of degree zero is $\xi_{V,f}$ and a number, and it
is linear in $f$. This is the form (7). Conjugation preserves commutators, and it takes $\mathfrak D_{V_a,F^a}$ to
$\mathfrak D'_{V_a,F^a\circ\Phi}$. $\square$

## 5. Low dimensions

The lowest dimensions are $3$ for even and $\frac72$ for odd fields. A field in $X_{V,f}$ on the set $A$ needs
$W_A\ge3$ or $\frac72$, and a number needs $W_A\ge0$. So a set $A$ has no contact at all if
$$
              \sum_{i\in A}(4-\Delta_i)>\bar w .                                                                                                                             \tag{26}
$$
For the supercurrent, $\bar w=\frac92$, and gluino bilinears, $\Delta_i=3$, there are no contacts with two or more
bilinears, and the one with one bilinear has no derivative. This is in the review of PR 966 in [PR
975](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/975). For the stress tensor,
$\bar w=5$, two bilinears can give one bilinear without derivatives or a number with at most three derivatives, and
three or more bilinears only a number.

## 6. Charges on coinciding products

**Fluxes.** Let $U=(U_\mu)$ be a conserved current: $U_\mu\in\mathcal V_u$ and
$\sum_\mu U_\mu e_\mu\in\mathcal N_{u+1}$. Let $f=1$ near $\operatorname{supp}\eta$, up to a constant element of
$\mathcal G$ of the parity of $U$, with a support away from $W$. Then
$$
      \omega\big(U_\mu(\partial_\mu f)\,T(e^{O(\eta)})\,W\big)=\mathfrak p_UZ[\eta;W],\qquad\mathfrak p_U=\partial_{\mathcal X_U}+b_U,                                             \tag{27}
$$
where $\mathcal X_U$, $b_U$ are $X_{V,f}$, $b_{V,f}$ for $V=\sum U_\mu e_\mu$ with $f$ replaced by one. This is (4),
because the support of $\partial f$ is away from that of $\eta$, so the current is not in the completed product. The
operator $\mathfrak p_U$ has constant coefficients and begins with the degree one, since
$\omega(U_\mu(\partial_\mu f))=0$. It does not depend on $f$. In the degree one it is the action of the flux of $U$ on
one field. For the currents $J_\alpha,\bar J_{\dot\alpha},\Theta_\nu$ these are the maps
$\mathsf Q_\alpha,\bar{\mathsf Q}_{\dot\alpha}$ and $-\partial_\nu$ on the profile, by Symmetry, Theorem 1, up to null
fields. In higher degrees it contains the contacts of the current with several coinciding fields.

**Lemma 4 (commutators).** *Let $U,U'$ be conserved currents, $f'=1$ near $\operatorname{supp}\eta$, and $f=1$ near
$\operatorname{supp}f'$, both away from $W$. Then*
$$
          [\mathfrak p_{U'},\mathfrak p_U]\,Z[\eta;W]=\omega\big(\overline O(\mathcal X_U^{(1)}[\xi'])\,T(e^{O(\eta)})\,W\big),\qquad O(\xi')=U'_\mu(\partial_\mu f') ,      \tag{28}
$$
*where $\mathcal X_U^{(1)}$ is the part of degree one and $\overline O$ is the centered field. So the commutator is
the flux of the variation of the current $U'$ under $U$.*

*Proof.* Consider $G=\omega(U_\mu(\partial_\mu f)\,U'_\nu(\partial_\nu f')\,T(e^{O(\eta)})\,W)$. The three groups have
disjoint supports. Use (27) for $U$ with the source $\eta+t\xi'$, where $f=1$. The derivative at $t=0$ gives
$G=\partial_{\xi'}(\mathfrak p_UZ)=[\partial_{\xi'},\mathfrak p_U]Z+\mathfrak p_U\partial_{\xi'}Z$. By (27) for $U'$
one has $\partial_{\xi'}Z=\mathfrak p_{U'}Z$ for all sources in the region where $f'=1$, and $\mathfrak p_U$ does not
leave this region. So $G=[\partial_{\xi'},\mathfrak p_U]Z+\mathfrak p_U\mathfrak p_{U'}Z$. Now use (4) for $U'$ with
the source $\eta+t\xi$, $O(\xi)=U_\mu(\partial_\mu f)$. On the support of $\xi$ the function $f'$ is zero, so $\xi$
does not occur in $X_{V',f'}$, $b_{V',f'}$, and
$G=\partial_\xi(\mathfrak p_{U'}Z)=\mathfrak p_{U'}\partial_\xi Z=\mathfrak p_{U'}\mathfrak p_UZ$. Together
$[\mathfrak p_{U'},\mathfrak p_U]Z=[\partial_{\xi'},\mathfrak p_U]Z$. The vector field
$[\partial_{\xi'},\mathcal X_U]$ is the part of $\mathcal X_U[\eta+\xi']$ that is linear in $\xi'$. A monomial that
contains $\xi'$ and $\eta$ is zero, since the supports are disjoint. So only $\mathcal X_U^{(1)}[\xi']$ is left. The
numbers are $b_U^{(1)}[\xi']$ and the mean value of the field. Their monomials are constants times derivatives of
$\partial_\nu f'$, so their integrals are zero. $\square$

**Theorem 3.** *Nothing is assumed on the vacuum energy. Let
$\mathfrak q_\alpha,\bar{\mathfrak q}_{\dot\alpha}$ and $\mathfrak p_\nu$ be the operators with
$\mathfrak q_\alpha Z=\omega(J_{\mu\alpha}(\partial_\mu f)T(e^{O(\eta)})W)$ for $f$ as in (27) without the constant,
and the same for $\bar J_{\mu\dot\alpha}$ and $\Theta_{\mu\nu}$. For all sources and all $W$ away from them*
$$
 \boxed{\ \{\mathfrak q_\alpha,\mathfrak q_\beta\}Z=\{\bar{\mathfrak q}_{\dot\alpha},\bar{\mathfrak q}_{\dot\beta}\}Z=0,\qquad
            \{\mathfrak q_\alpha,\bar{\mathfrak q}_{\dot\alpha}\}Z=-a\,t^\nu_{\alpha\dot\alpha}\,\mathfrak p_\nu Z\ } .                                                         \tag{29}
$$
*Moreover
$[\mathfrak p_\nu,\mathfrak q_\alpha]Z=[\mathfrak p_\nu,\bar{\mathfrak q}_{\dot\alpha}]Z=[\mathfrak p_\nu,\mathfrak
p_\rho]Z=0$.*
*So the operators $\{\mathfrak q_\alpha,\mathfrak q_\beta\}$,
$\{\bar{\mathfrak q}_{\dot\alpha},\bar{\mathfrak q}_{\dot\beta}\}$ and
$\{\mathfrak q_\alpha,\bar{\mathfrak q}_{\dot\alpha}\}+a\,t^\nu_{\alpha\dot\alpha}\mathfrak p_\nu$ are combinations
(8) of null fields with functionals $F^a$ of degree at least one, and so are the commutators with $\mathfrak p_\nu$.
The fluxes themselves obey
$\{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}=a\,t^\nu_{\alpha\dot\alpha}\mathsf p_\nu$. The minus sign in (29)
arises because operators on the sources are composed in the opposite order.*

*Proof.* The variations of the currents under $J$ and $\bar J$ on separated words are known. By (17) of Algebra one
has in the older functional, modulo null fields,
$$
   \mathsf Q_\alpha\bar J_{\mu\dot\alpha}=a\,t^\nu_{\alpha\dot\alpha}\big(\Theta-\tfrac12\mathcal C^1+\tfrac\varsigma4\mathcal C^3\big)_{\mu\nu},\qquad
   \bar{\mathsf Q}_{\dot\alpha}J_{\mu\alpha}=a\,t^\nu_{\alpha\dot\alpha}\big(\Theta+\tfrac12\mathcal C^1+\tfrac\varsigma4\mathcal C^3\big)_{\mu\nu} .
$$
By the proof of (15) there $\mathsf Q_\alpha J_{\mu\beta}$ is an improvement. An improvement is
$\partial_\rho B_{\rho\mu}$ with an antisymmetric $B$. Its flux is zero, since $\partial_\rho\partial_\mu f'$ is
symmetric. These proofs have no hypothesis on the vacuum energy, which enters only as a number that is added to
$\Theta_{\mu\nu}$. (10) and Theorem 2 (b) of Older fields carry the equations over to $\omega$ beside all lower words,
also without this hypothesis. Here all fields have a dimension of at most $4$. By Theorem 2 (c) there,
$r(v\,e_\mu)=(Uv)\,e_\mu$ for the bilinears $v$, so the images of the improvements are improvements. By Generation,
Corollary 1 (b), lower words are enough to test an equation modulo null fields. All these are equalities of single
fields modulo null fields, so by (1) they hold beside $T(e^{O(\eta)})W$ on the support of $\partial f'$, up to numbers
that vanish as in Lemma 4. Let $U=\varepsilon J_\alpha$ and $U'=\bar\varepsilon\bar J_{\dot\alpha}$ with odd
$\varepsilon,\bar\varepsilon\in\mathcal G$. Then $\mathfrak p_U=\varepsilon\mathfrak q_\alpha$ and
$\mathfrak p_{U'}=\bar\varepsilon\bar{\mathfrak q}_{\dot\alpha}$, so
$[\mathfrak p_{U'},\mathfrak p_U]=\varepsilon\bar\varepsilon\{\mathfrak q_\alpha,\bar{\mathfrak q}_{\dot\alpha}\}$.
The variation of $\bar\varepsilon\bar J$ under $\varepsilon J$ is
$-\varepsilon\bar\varepsilon\,\mathsf Q_\alpha\bar J$. So (28) gives the last equation of (29), and in the same way
the others. For the commutators with $\mathfrak p_\nu$ take $U=\Theta_\nu$. By the first line of (2) in Symmetry
$\mathcal X_U^{(1)}[\xi']=-\partial_\nu\xi'$ up to null fields. So the right side of (28) is the value of
$-U'_\mu(\partial_\mu\partial_\nu f')$. This is a null field on the profile $\partial_\nu f'$ beside
$T(e^{O(\eta)})W$, and its number is a multiple of $\int\partial_\nu f'=0$. The operators in the last statement are
proper local operators with constant coefficients. They annihilate $Z$ for all sources, so Theorem 2 (a) applies.
$\square$

So on products with coincidences the charges close up to the field equations and the other null fields, as in the
classical theory with sources for all composites. The contacts with several fields enter in (29) and are consistent.

*What (29) does not say.* $W$ is away from the sources. That the total flux around all fields vanishes, with $W=1$, is
not shown here for coinciding fields. For the same reason $\mathfrak p_\nu$ is not identified here with the
translation of all sources, in degree two and higher. PR 972 states this for the stress tensor.

## 7. What this gives and what it does not

* **E10.2.** The remark at the end of FE lists as open that the contacts of the renormalized equations have in the
  limit the form of local fields $T(C_AO_{A^c})$. This is Theorem 1, for both equations with all derivatives,
  multiplied by every polynomial.
* **E12.2, E13.2.** Every conserved current, any number of them, beside any polynomial fields at all coincidences: the
  divergences are given by local operators, and the numbers in them satisfy (10). For $J$ with $\bar J$ the total flux
  of the contact is identified by (29).
* **E15.2, E16.2.** The proper local first-order identities of the generating functional of all polynomial local
  fields that hold beside every separated product are determined: they are generated by the null fields, form a closed
  algebra, and their numbers satisfy the consistency conditions.

It does not give the following.

* Values of the coefficients $C_{A,\beta}$, $s_{A,\beta}$, or their dependence on the scale.
* That the contacts of the currents can be made minimal by Proposition 1, or that the numbers $b$ can be removed. (10)
  is a condition on them and not its solution. For the divergences of $J$ and $\bar J$ beside $J$, $\bar J$ and the
  gluino bilinears, and for zero vacuum energy, the numbers are treated in the older functional in [Ward
  numbers](overlap_ward_numbers_dec26.md), blob **104952de812bf6e26c15c6c6e9cc9f2222f0ff49**. The numbers of $\Theta$
  are not treated there.
* The local form of the contact of $J$ with $\bar J$, with its derivative and improvement terms. Only its total flux
  is given by (29).
* Identities of second or higher order in the derivatives $\partial/\partial\eta$, identities with terms without a
  source, and identities that hold for $W=1$ only. An example of the last kind is the translation of all sources, by
  Translations (1).
* The transformation of the operators under reflection, conjugation and permutations of the fields, and the moments of
  the stress tensor.
* A covariant choice of the products under $\operatorname{Spin}(4)$. For this see PR 972 and
  [Covariance](overlap_full_action_covariance_dec26.md) of PR 981.
* The original measured sources: links, elementary fields, or an equation with open color. Sources of the microscopic
  action that are not gauge-invariant local polynomials. The gauge variation of a marked functional.
* Identities at a finite cutoff or period, or uniform in the number of fields.
* The global identities with $W=1$ for coinciding fields. For these see Ward of PR 981.
* The value of the vacuum energy. It is not used.

Whether a gate can be raised is for a grade review.

## 8. Finite check

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_schedule_null_operators_dec26.py

[The checker](check_overlap_schedule_null_operators_dec26.py) makes $2877$ comparisons in exact arithmetic. It tests

* (9) and the weights in a classical model on the line. The fields are the monomials in the jets of one function, and
  the null fields come from its variations by $f$ times a polynomial. The commutator is compared with the variation
  that belongs to the bracket. For a second choice of $X_{V,f}$, with the derivatives moved to the sources, it agrees
  up to null fields only, as in Corollary 1 (a);
* a Gaussian chain with three sites in the middle and one outer site on each side. The null fields beside the outer
  sites are exactly the rows and the constant, by ranks. (4) holds through the second degree in the sources with all
  coincidences, two null factors can be removed in both orders, and (9) holds, with the constant as one of the
  monomials;
* (4), (9)–(12) in a model with one variable and fields $\varphi^j-c_j$, as power series in the sources, with numbers
  that are not zero. For (12) the changes $Y$ of degree two and $r$ of degree one and two are random. This test is
  taken over from the second reader;
* the sign in (29) on graded sources, with random odd maps;
* the exponents in (16) and the lists in §5;
* the normal form (24) for two sources in one dimension. It is compared with a closed formula, and the total derivative
  with the multinomial Leibniz rule, so that both do not depend on the routine for derivatives.

It tests no estimate of the packets. Lemmas 1–3, (28) and the flux of the improvements are not tested.

## 9. Review

Two separate agents of the author's model family read the note against its inputs. This is an AI review inside one
model family, not a cross-family review.

* The first one read §§1–3. It found that the first version kept a false cut of the chains at sites where $b_N$
  changes, that $\sigma_N\to0$ for $u<0$ was false without a condition on the local numbers, and that the definition
  of a contact insertion lacked the covariance under translations. There were six smaller points. In a second reading
  it closed all nine, and it found one wrong sentence in the proof of Lemma 3 and a missing reason for the choice of
  $p$. Both are repaired in the way it proposed.
* The second one read §§1 and 4–8 and the checker. It showed that the proof of Theorem 2 (a) fails for terms without a
  source, with a counterexample to the step. The theorem is now about proper operators. It noticed that Theorem 3
  needs no hypothesis on the vacuum energy, and that most of the comparisons in the first checker could not fail.
  These were removed, and its own model with one variable was added. In a second reading it closed all ten findings
  and gave five small corrections, which are made.

Two readers of another model family (OpenAI) read the first published version, the head 91fe7e7d, in [PR
983](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/983).

* One ran the checker and ten mutants of it. The checker missed one, which drops the derivative of the coefficient in
  the normal form. It asked for a test that does not share the routine for derivatives. This is now in §8, and the
  mutant is rejected.
* The other one gave a conditional acceptance of the contact recursion, of Theorem 2 (a), of the bracket and of the
  change of the scheme, under the cited hypotheses. It asked for two explicit points: the position at which the profile
  is read, now (14a), and the parity of the weights, now *Parity and weight* in §2.

The new text of these points was not read again by anyone. Neither reader asked for a grade.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
