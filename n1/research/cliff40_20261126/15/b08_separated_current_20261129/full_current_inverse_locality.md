# Locality of the complete signed current inverse

29 November 2026, Asia/Shanghai. Human owner: Li Botao. Authors:
ChatGPT, GPT-6 Astra Pro, /root and /root/relative_current.
Task cliff40-15, Issue 149, pull request 166.
Scientific input: a1045ef91d6461db42e1b38ee3d5e332fe348456.

The entire original current two-point inverse has exponential decay
with lattice length at most \(512\log N/c_{26}\) on the stated signed
bare-mass interval. The argument retains the complete source when
conditioning the difference produced by a scalar spacetime weight.
It uses the original current's positive good-field energy in that
comparison. No separated current entry is inverted.

/root/relative_current supplied the direct whole-source weighted
Dirac resolvent argument; /root supplied its refinement in the
original good-current energy. Both authors independently checked the
complete derivation. The companion signed-conditioning theorem and
this manuscript also have separately written analytic reviews.

Every original link, color, spinor output, Majorana occupation,
clover leaf, source minor and thermal sign remains. The result
concerns this full two-point inverse. It does not assert locality
of the whole interacting source hierarchy, a mass gap, a physical
numerator sign, or admissible tuning.

## 1. Original domain and conclusion

Use exactly the finite hypotheses (1)--(2) of
[the companion theorem](conditioning/signed_mass_full_current.md),
including its inherited \(c_{26}\), \(u=c_{26}g^2\), \(\eta_N\), and event G.
The mass interval is \(-u/2\le m\le1/2592\).
The notation \(\operatorname{dist}_N(x,y)\) means the nearest-neighbor
graph distance on the original four-dimensional periodic torus.
The antiperiodic fermion seam changes transport signs, not this
distance. Each displayed block norm retains all four output
spinors. The entire spacetime matrix is inverted before a block
is read.

At finite coupling,

\[
\boxed{\begin{aligned}
&\left\|
\left(
[\langle\chi(z)\chi(w)^T\rangle_m C]_{z,w}^{-1}
\right)_{x,y}\right\|\\
&\qquad\le
\frac{\exp(1)\pi\,2^{37}49^4\beta}{3}
\exp[-u\operatorname{dist}_N(x,y)/512].
\end{aligned}}
\tag{1}
\]

On the prescribed coupling and the companion's explicit sufficient
tail,

\[
\boxed{\begin{gathered}
c_{26}=\frac1{335542704525\cdot2^{254056}},\\
3\mid N,\quad N\ge c_{26}^{-2},\qquad
-\frac{c_{26}}{2\log N}\le m\le\frac1{2592},\\
\left\|
\left(
[\langle\chi(z)\chi(w)^T\rangle_m C]_{z,w}^{-1}
\right)_{x,y}\right\|
\le
\frac{\exp(1)\pi\,2^{39}49^4\log N}{3}
\exp\!\left[
-\frac{c_{26}\operatorname{dist}_N(x,y)}{512\log N}
\right].
\end{gathered}}
\tag{2}
\]

The resulting length in lattice units, divided by N, satisfies

\[
\frac{512\log N}{c_{26}N}\longrightarrow0.
\tag{3}
\]

For fixed physical side length, multiplying (3) by that side
length gives the corresponding length in physical units.

## 2. Two full inverse-energy identities

The companion's original good event satisfies

\[
\operatorname{Re}D_W(m)>\frac u2I,\qquad
\operatorname{Re}D_W(m)^{-1}\ge\frac1{16}I,\qquad
\|D_W(m)^{-1}\|\le\frac2u.
\tag{4}
\]

For a full original color-spinor h, both nonnormal identities

\[
\begin{aligned}
D_W^{-1}(\operatorname{Re}D_W)D_W^{-\dagger}
&=\operatorname{Re}D_W^{-1},\\
D_W^{-\dagger}(\operatorname{Re}D_W)D_W^{-1}
&=\operatorname{Re}D_W^{-1}
\end{aligned}
\tag{5}
\]

hold. Expanding the Hermitian part on either left side gives one
half of \(D_W^{-1}+D_W^{-\dagger}\). Thus (4) implies

\[
\boxed{\begin{aligned}
\|D_W^{-1}h\|^2
&\le\frac2u\operatorname{Re}(h^\dagger D_W^{-1}h),\\
\|D_W^{-\dagger}h\|^2
&\le\frac2u\operatorname{Re}(h^\dagger D_W^{-1}h).
\end{aligned}}
\tag{6}
\]

All statements in this section hold on G. No inverse is defined
on the complementary singular backgrounds in this proof.

## 3. Scalar conjugation of the original nearest-neighbor matrix

Fix any original site y. Conjugate the full original Dirac matrix
by multiplication by

\[
\exp[u\operatorname{dist}_N(\,\cdot\,,y)/512].
\tag{7}
\]

This scalar acts as the identity on spin and color.
Across each original nearest-neighbor bond the distance changes
by at most one, including a seam crossing. The diagonal mass
term is unchanged. The eight original oriented hopping terms
each have norm at most one. Their complete difference therefore
obeys

\[
\begin{aligned}
&\left\|
e^{u\operatorname{dist}_N(\cdot,y)/512}D_W
e^{-u\operatorname{dist}_N(\cdot,y)/512}-D_W
\right\|\\
&\qquad\le8(e^{u/512}-1)
\le\frac u{32}.
\end{aligned}
\tag{8}
\]

For the last inequality, \(0<u\le1\) and
\(e^v-1\le v/(1-v)\le2v\) for \(0\le v\le1/512\).
Together with (4), the norm of \(D_W^{-1}\) times the difference
in (8) is at most \(1/16\). The exact resolvent identity and
the convergent geometric series for identity plus that product
give

\[
\left\|
e^{u\operatorname{dist}_N(\cdot,y)/512}D_W^{-1}
e^{-u\operatorname{dist}_N(\cdot,y)/512}h
\right\|
\le\frac{16}{15}\|D_W^{-1}h\|
\le2\|D_W^{-1}h\|.
\tag{9}
\]

Apply the resolvent identity once more, retaining the two distinct
orders in (6). Equations (6), (8), and (9) imply

\[
\boxed{\begin{aligned}
&\left|h^\dagger
\left(
e^{u\operatorname{dist}_N(\cdot,y)/512}D_W^{-1}
e^{-u\operatorname{dist}_N(\cdot,y)/512}-D_W^{-1}
\right)h\right|\\
&\qquad\le
\frac u{32}\,\|D_W^{-\dagger}h\|\,2\|D_W^{-1}h\|\\
&\qquad\le\frac18\operatorname{Re}(h^\dagger D_W^{-1}h).
\end{aligned}}
\tag{10}
\]

No normality, commutation of the density with a derivative, or
untransformed source substitution is used.

## 4. Restore the complete signed source before taking an inverse

For an arbitrary original full spacetime spinor xi, the companion
uses the complete two-current polynomial paired with xi and
followed by C. Its Wick value on G is the positive vacuum Pfaffian
times

\[
\sum_{x,z}\xi(x)^\dagger
\sum_{j,k}\gamma(F^j(x))(D_W^{-1})^{jk}_{xz}
\gamma(F^k(z))^\dagger\xi(z).
\tag{11}
\]

The complete color-spinor h in (10) is now exactly the full row
in (11). The scalar weight (7) commutes with the site-diagonal
curvature row. Thus (10) applies to the complete scalar source
difference between the weighted and original full current matrix.

Two applications of the inherited degree-26 source probability
are necessary. First apply it to the unweighted current polynomial.
On G, (4) bounds the modulus of its Wick value by \(32/u\)
times its real part. Therefore its complementary absolute integral
is at most

\[
\frac{32\eta_N}{u(1-\eta_N)}
\]

times the real integral on G. The factor obeys

\[
\frac{32\eta_N}{u(1-\eta_N)}
\le\frac{32u}{649}\le\frac{32}{649}<\frac12.
\tag{12}
\]

Consequently the normalized real integral of (11) over G is at
most twice the real quadratic form of the **actual signed**
complete current matrix.

Second apply the same event bound to the **whole polynomial
difference** produced by (7), for the same xi. This is still a
complete original two-current source polynomial. The weights
are fixed scalars at the endpoints, so they change its coefficients
but not its single-link degree, which remains at most 26.
The original event bound is uniform in all those coefficients,
even when an individual scalar weight is large. It applies to
the complete difference, before any triangle inequality between
its separately integrated terms.

The total absolute integral of this difference is at most
\(1/(1-\eta_N)\) times its absolute integral over G. By
(10)--(12), after division by the same original positive \(Z_m\),

\[
\begin{aligned}
&\left|\sum_{x,z}\xi(x)^\dagger
\left(
e^{u[\operatorname{dist}_N(x,y)-\operatorname{dist}_N(z,y)]/512}-1
\right)
\langle\chi(x)\chi(z)^T\rangle_m C\,\xi(z)\right|\\
&\qquad\le
\frac1{4(1-\eta_N)}
\operatorname{Re}\sum_{x,z}\xi(x)^\dagger
\langle\chi(x)\chi(z)^T\rangle_m C\,\xi(z)\\
&\qquad\le
\frac12\operatorname{Re}\sum_{x,z}\xi(x)^\dagger
\langle\chi(x)\chi(z)^T\rangle_m C\,\xi(z).
\end{aligned}
\tag{13}
\]

Here \(\eta_N\le1/650<1/2\). Every complementary and singular
configuration was treated through its full source polynomial.
The normalization has not changed, and neither independent
integrations nor endpoint source factors have been identified
with one another.

## 5. Invert the complete matrix and read its original blocks

Equation (13) implies that the Hermitian part of the full current
matrix conjugated by (7) is at least one half of the Hermitian
part of the original full current matrix. The companion theorem
provides its quantitative **coercivity**, not just its inverse
norm:

\[
\operatorname{Re}
[\langle\chi(x)\chi(z)^T\rangle_m C]_{x,z}
\ge
\frac3{\exp(1)\pi\,2^{36}49^4\beta}I.
\tag{14}
\]

The conjugated matrix therefore has smallest singular value at
least \(3/[\exp(1)\pi\,2^{37}49^4\beta]\). Its entire inverse has
norm at most \(\exp(1)\pi\,2^{37}49^4\beta/3\).

Scalar conjugation and inversion commute exactly on this full
finite matrix. Since the weight at y is one, its \((x,y)\) inverse
block is the original \((x,y)\) inverse block multiplied by
\(\exp[u\operatorname{dist}_N(x,y)/512]\).
Removing that scalar proves (1). Substituting
\(u=c_{26}/\log N\) and \(\beta=4\log N\) proves (2)--(3).

## 6. Exact scope and sources

The positive quantity in (13) is the real quadratic form of the
entire integrated current kernel, with its contact retained.
This theorem does not compare a different ordered Ward remainder
with the original separated current at \(t=N/3\). It does not
control the reciprocal of that separated entry, the original
mixed determinant, or a mass-tuning numerator.

The signed interval remains inside the inherited vanishing
odd-sector window. The result supplies a complete two-point
inverse on that interval, with a locality bound uniform in its
masses. It does not assert the same bound on a critical trajectory
whose location has not been established.

The four immutable inputs are recorded in
[the companion source registry](conditioning/source_registry.json).
The full hopping matrix, current source sign, contact and
coefficient-uniform minor probability are used with precisely
their original scopes.
