# Comparing the physical overlap and the symmetric difference on one localized spinor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. A local error in counting norm

Work in lattice units on the actual periodic gauge torus with the
four flat antiperiodic spin transitions. Use fundamental $SU(2)$ links,
adjoint spinors and the original admissible collar. Write $T_i$ for
unitary forward covariant shifts including the signs. Put
$$
 \nabla_i=T_i-1,\qquad \delta_i=(T_i-T_i^*)/2,\qquad
 A=\sum_i\gamma_i\delta_i,\qquad
 H_0=-1+\tfrac12\sum_i\nabla_i^*\nabla_i+A,\qquad
 D=(1+H_0|H_0|^{-1})/2 .
$$
Use Hermitian Euclidean Clifford matrices. All norms on site sets
are counting norms, with Euclidean fiber. We use the Wilson gap and
upper bound $1/2\le H_0^*H_0\le49$ of
[Plaquettes (2)–(3)](../overlap_adjoint_20261205/plaquette_low_mode_count.md).
The signs on each face cancel, so that proof is unchanged on all
four seams. $D$ may have kernel.

For a vector $w$ set
$$
 h=\|w\|_4,\qquad e^2=\sum_i\|\nabla_i w\|_2^2,\qquad
 r_p=\|1-U_p\|_{\rm fund},\qquad
 R_\rho(y)=\sum_{p\ {\rm positive\ faces}}
                     e^{-\rho\,{\rm dist}(p,y)}r_p .
$$
Distance is graph distance to the nearest vertex, periodic. The
four-norm comparison in
[Weak §§1–3](../mass_gap_actual_weak_cap_and_local_contact_third_jet_audits_20261229/D01-original-global-weak-covariant-four-norm-gradient-and-true-tangent-comparison-dec29.md)
uses a small maximum chord. Here the error will be in two-norm and
will carry the vector on the **input** side of each path difference.
This distinction matters even on a weak region when $\|w\|_2/h$ grows.

**Proposition.** There is a fixed $\rho>0$ such that for every $\epsilon>0$
there is a $C_\epsilon$ independent of period and field with
$$
 \boxed{\displaystyle
 \|Aw\|_2+\sum_{i,j}\|\nabla_i\nabla_j w\|_2
 \ \le\ \epsilon e+C_\epsilon\big(\|Dw\|_2+\|R_\rho w\|_2\big).}       \tag{1}
$$
In particular if $w\ne0$ and both terms in parentheses are $o(h)$,
the left side is $o(e+h)$. This follows by fixing $\epsilon$ before
the limit, then sending it to zero.

## 2. Covariant multiplication with a weighted error

For a free matrix kernel $f(z)$ on $\mathbb Z^4$ write $C(f)$ for
the sum of the shifted matrices, using one coordinate-ordered
shortest path for each **lifted** displacement $z$. Periodize the
sum with its actual transition signs. The operator norm is at most
$\sum_z\|f(z)\|$. In a product $C(f)C(g)$, sorting the two paths to
the path in $C(fg)$ takes at most $C(1+l)^2$ swaps and deletions when
$l=|z|_1+|z'|_1$. Here $fg$ denotes composition of free symbols.
A deletion is exact. Each swap costs at most twice the chord of
one face times the norm of the input at $y=x+z+z'$. That face
is within $2l+2$ of $y$. This statement includes wrapping paths
because the total lifted displacement and spin transition do not
change. Translation in the norm and the triangle inequality give
$$
 \|(C(f)C(g)-C(fg))w\|_2
 \le C\!\!\sum_{z,z'}\!\|f(z)\|\|g(z')\|(1+l)^2
                   e^{\rho(2l+2)}\ \|R_\rho w\|_2 .                 \tag{2}
$$
The same proof works for any fixed concatenation. In particular
the discrepancy for a fixed finite word of shifts costs $C\|R_\rho w\|_2$.

Use subscript $0,\mathrm{free}$ or a lower-case symbol for the infinite
flat kernels. Choose $M\ge7$, and put
$B=1-H_0^*H_0/M^2$, with free counterpart $b$. Both are positive
contractions of norm at most $\lambda=1-(2M^2)^{-1}<1$ and range two.
Group the free entries of $b^j$ **before** taking absolute values.
They vanish for $|z|_1>2j$ and each has norm at most $\lambda^j$.
The same range and block estimate hold for $B^j$ on the torus.
In particular both the finite and the infinite overlap have uniform
exponential tails by the binomial expansion of the inverse square root.

Apply the finite-word form of (2) to $B C(b^j)-C(b^{j+1})$, using
the short path representation of the first $B$ only. The norm on
$w$ is at most $C(1+j)^6 e^{\rho(4j+6)}\lambda^j\|R_\rho w\|_2$.
Indeed the first factor has bounded length and total coefficient,
and the second has $O((1+j)^4)$ grouped offsets. Now
$$
 B^n-C(b^n)=\sum_{j=0}^{n-1}
       B^{n-1-j}\big(B C(b^j)-C(b^{j+1})\big).
$$
The leading powers cost $\lambda^{n-1-j}$ in two-norm. Choose
$\rho$ so small that $\lambda e^{4\rho}<1$. Sum the identity
with binomial coefficients $\binom{2n}{n}4^{-n}\le1$ and apply
the same short-path estimate for left multiplication by $H_0/M$.
Writing $d$ for the free half-overlap gives
$$
                  \|(D-C(d))w\|_2\le C\|R_\rho w\|_2 .              \tag{3}
$$
Decrease $\rho$ once if necessary so the exponential moment of $d$
in (2) is finite. In particular (2) can now be used with $g=d$
and any trigonometric polynomial $f$, with a constant depending on
that polynomial.

## 3. Removing the pole at the origin

The free symbol $d$ has $d^*d=c(p)^2\,1$, with the only zero at
$p=0$ and $c(p)^2\asymp |p|^2$ there. Indeed $H_0$ has scalar part
$\sum_i(1-\cos p_i)-1$ and skew part $i\gamma\cdot\sin p$.
The scalar part is positive at every other corner. At the origin
$2d=i\gamma\cdot p+O(|p|^2)$.

Take $g=(e^{ip_i}-1)(e^{ip_j}-1)$ or $g=i\gamma\cdot\sin p-2d$.
Both vanish to order two. For any $\epsilon'>0$ there is a
trigonometric matrix polynomial $P$ such that $b_1=g-Pd$ satisfies
$$
             b_1(0)=0,\qquad \sum_z |z|_1\|\widehat b_1(z)\|
                                  \le\epsilon'.                   \tag{4}
$$
To see this, let $\chi$ be smooth, one near zero and supported in
the unit ball. For $0<\ell<1$ use the smooth multiplier
$(1-\chi(p/\ell))g d^*/c^2$, zero near the origin. The error after
multiplication by $d$ is $\chi(p/\ell)g$. Its Fourier coefficients
are at most $C\ell^6(1+\ell |z|_1)^{-8}$ by rescaling and eight
derivatives on a fixed compact set. Its first absolute moment is
$O(\ell)$. Fix $\ell$ small, then truncate the smooth multiplier
in the absolute first-moment algebra, including the unweighted
sum. Multiplication by $d$ is continuous there. The value at zero
in (4) is the value of the symbol, and stays zero after truncation.

Subtract the identity shift in every term of $C(b_1)$ using (4).
Telescoping a lifted path on $w$ costs at most $|z|_1 e$, by
unitarity, including for a negative step. Consequently
$\|C(b_1)w\|_2\le\epsilon' e$. Apply (2)–(3) to $C(Pd)$ to get
$$
 \|C(g)w\|_2\le\epsilon' e+
                     C_{\epsilon'}(\|Dw\|_2+\|R_\rho w\|_2).
$$
In the first case undo the sorting of the two shifts by (2).
In the second restore $2D$ using (3). Choose $\epsilon'$ small
enough for the finite sum in (1). This proves the proposition.
In particular no inverse on the actual low spectrum, nor a smooth
limit of the gauge background, was used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
