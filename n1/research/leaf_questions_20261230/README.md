# Three questions about the lattice leaves: residual mass, averaged scalar, reflection planes

[Issue 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), questions 3, 4 and 5 of the
[comparison of the leaves with the notes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8210494141).
Related: [Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task overlap-adjoint-20261205, U1.
Li Botao, operator. Claude Opus 5.6 (Anthropic), author, 30 December 2026 UTC.
**These are AI arguments on paper, conditional on the notes below and not yet reviewed. Nothing here is in Lean. No grade is requested.**

## 0. Answers

* **Question 3, `PlusMass`: yes.** In dimension 3 every gauge-invariant bare stencil *is* a field of the notes, and its only subtraction is a number, also at positive mass. So #1628 applies to the bare plus bilinear as it stands.
* **Question 4, averaged scalar: yes.** The averaged scalar changes a separated field only by a number, and this number is local: it is at most a constant times the number of unit cells that the support meets. This is enough for Limits (6), (7) and for Operators (11), with the same powers of the distance.
* **Question 5, reflection at a fixed period: yes.** The limit at each fixed period is invariant under all real translations. So positivity passes from the link planes of the notes to every real plane, also to the coordinate plane 0 of `ReflectionPositive`. The shift by half a spacing never occurs.

| Name here | Note | Blob | Used |
|---|---|---|---|
| Products | [products](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md) | `6e9b4c707fe61b3e652d119cd70eb058fc749b41` | (2), (3), §§4–5 |
| Columns | [columns](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) | `0af3494e8e99bbc22130965f8848da43fbe0af50` | §1, (5), (7) |
| Limits | [limits](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md) | `6cb1cb6755310124994ad9b99596bf95b2c66336` | (1), (6)–(8) |
| Translations | [translations](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md) | `5f988c639db34254db83b538ce41e709b3d2a66e` | (3)–(5), §§3–4 |
| Reflection | [reflection](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md) | `beb174559c379ad9e4ffc9b8e89671e49aeee1ba` | (1), §5 |
| Operators | [operators](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md) | `5fdc4007b02847b5bae766d53876d553a19fee4e` | Proposition 1 |
| Mixed | [mixed products](../mass_gap_d01_common_residual_trajectory_20261229/products.md) (#1628) | `66517c580bb313e7e39b2dd7e772f139223d7f7b` | §§1–4 |

The notes speak about ordered fields. The passage to `Raw` fields is #1884 at mass zero and at the residual mass, and [#1910](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1910), Theorem 2, for a fixed period without cells. $\omega_{d,N}$ is the normalized functional at period $d$ and cutoff $N$, and
$M_{0,N}=a_0/a_N$.

## 1. The averaged scalar (question 4)

Take a word of fields $\Phi_i(f_i)$ with supports at positive distance, with the scalars of Products. The averaged scalar of Translations §2 multiplies the source polynomial by $e^{D}$. The coefficients of $D$ for two or more separated labels are zero (Translations, after (5)). So the new fields are
$$
  \overline\Phi_i(f)=\Phi_i(f)+D_i(f),\qquad D_i(f)=(P_NK_i)(f)-K_i(f),\qquad K_i(f)=\omega_{d,N}(\Phi_i(f)),                                       \tag{1}
$$
where $P_N$ is the mean over the translations by $a_N\mathbb Z^4\cap[0,a_0)^4$. For $f$ on the box let $\nu(f)$ be the number of cells of a fixed grid of side about one that meet its support.

**Lemma 1.** *There are $m$ and $C$, which depend on the label only, such that for each large period $d$ and $N\ge N_0(d)$, for all $f$,*
$$
     |D_i(f)|\le C\,\nu(f)\,\|f\|_{C^m}.                                                                                           \tag{2}
$$

*Proof.* Cut $f$ by a partition of unity into at most $C\nu(f)$ pieces with support of size about one. $D_i$ is linear, so take one piece. It and its translates by $[0,a_0]^4$ lie in one cell of Limits (8), for a suitable choice of the cell walls. With the identity in all other cells, Limits (8) bounds the *cutoff limits* of $K_i$ on these
profiles by $C\|f\|_{C^{m-1}}$, uniformly in $d$. For finite $N$ argue by contradiction at a fixed $d$. If there were $N_j\to\infty$, unit profiles $f_j$ in $C^m$ and translations $v_j$ with $|K_i(T_{v_j}f_j)|\ge2C$, then a subsequence of $T_{v_j}f_j$ would converge in $C^{m-1}$. By Limits (1) the functionals are equicontinuous there, so
a limit functional would violate (8). There are finitely many cells at a fixed $d$. $\square$

**`FilledCells`, Limits (6), (7).** Let a word have at most $k$ unit fields in each cell. Expand the product of (1):
$$
   \prod_i\overline\Phi_i=\sum_S\ \prod_{i\in S}D_i(f_i)\ \prod_{i\notin S}\Phi_i .                                                        \tag{3}
$$
Each remaining word again has at most $k$ unit fields in each cell, so it is at most $K^{\#\rm cells}$. There are at most $2^{k\#\rm cells}$ sets $S$, and each number is at most a constant $C_\ell$ for the cell side $\ell$. So the bound holds with $(2\max(1,C_\ell))^kK$ in the place of $K$. The threshold for $N$ does not depend on the word.
If a cell holds groups with coincident labels, use the coefficients of $e^D$ for the subsets of one group. They are bounded in the same way, because each is a finite polynomial in the values of $\omega_{d,N}$ on translated words in one cell.

**`ManyFields`, Operators (11).** Here the supports may be large and close to each other, at distance $\varepsilon\le1$ at least, and the constants must not see their number.

*The supports share the volume.* In the cells that meet $\operatorname{supp}f_i$ choose one point of the support each, but only from cells whose indices have fixed parities. This gives at least $\nu(f_i)/16$ points at mutual distance at least one (up to the constant of the grid). Points of different supports have distance at least $\varepsilon$. So the balls of radius
$c\,\varepsilon$ about all these points are disjoint on the torus, and
$$
   \sum_i\varepsilon^4\nu(f_i)\le C\,d^4 .                                                                                       \tag{4}
$$
*Each number costs a power of the distance.* Since $x\le e^x$, one has $\nu(f_i)\le\varepsilon^{-4}e^{\varepsilon^4\nu(f_i)}$. With (2) and (4)
$$
   \prod_{i\in S}|D_i(f_i)|\le e^{Cd^4}\prod_{i\in S}\big(C\varepsilon^{-4}\|f_i\|_{C^m}\big).                                              \tag{5}
$$
Use (3), Operators (11) for the fields outside $S$, and (5). The number $2^n$ of the sets $S$ goes into the constants of the fields. So **(11) holds with the averaged scalar, with the same $K$** (there $K\ge33$), with a larger $C$ and with $\max(j_1,m)$ derivatives. As in the note, the threshold for $N$ may depend on the word. $\square$

## 2. Reflection at every real plane at a fixed period (question 5)

Let $\overline\omega_d$ be a limit of $\overline\omega_{d,N}$ for $N\to\infty$ at a fixed selected period.

**Proposition 2.** *For each axis, each real $u$ and all words $F_1,\dots,F_n$ whose supports are compact in the open half $(u,u+d/2)$ of the torus, the matrix $\overline\omega_d((\Theta_uF_s)F_{s'})$ is positive semidefinite.*

*Proof.* Take a link plane $q=(k+\frac12)a_0$ on this axis and let $v$ be the vector $q-u$ in the normal direction. Translations §3 proves that $\overline\omega_d$ is invariant under **all** real translations; this step is done there at a fixed period, before the period limit. On words $\Theta_qT_v=T_v\Theta_u$. So
$$
    \overline\omega_d\big((\Theta_uF_s)F_{s'}\big)=\overline\omega_d\big(T_v((\Theta_uF_s)F_{s'})\big)=\overline\omega_d\big((\Theta_qT_vF_s)\,T_vF_{s'}\big).      \tag{6}
$$
The words $T_vF_s$ have compact support in $(q,q+d/2)$, so they have a positive distance from *both* reflection planes $q$ and $q+d/2$. For them Reflection §1, Claim (1), gives positivity at the fixed period with the scalars of Products, and Translations (9) carries it to the averaged scalar, also at a fixed period. $\square$

*Signs at the seam.* Use the chart $(q-d/2,q+d/2)$ of the lift for all words. The seam of the spin can be moved to its end by the change $\psi\to-\psi$ on the sites in between, which is an exact symmetry of the integral. In this chart no support crosses the seam.

**The leaf `ReflectionPositive`.** It asks for a finite cutoff, for the coordinate plane $u=0$, and with an error $\eta$ for $N\ge N_0$, where $N_0$ depends on the words. Suppose it fails for some words, $c$ and $\eta$. Then for infinitely many $N$ the number $q_N=\sum\bar c_sc_{s'}\overline\omega_{d,N}((\Theta_0F_s)F_{s'})$ has distance at least $\eta$ from
$[0,\infty)$. These numbers are bounded by Limits (1). Pass to a subsequence on which all the words converge. By Proposition 2 the limit of $q_N$ is in $[0,\infty)$, a contradiction. $\square$

The plane 0 need not be a symmetry plane of any lattice. At a finite cutoff $\Theta_0F$ is only the word with the reflected labels and the profiles $f(\,\cdot\,)$ reflected at 0. So no statement about a shift by $a_N/2$ is needed. The answer uses the averaged scalar: the scalar of Products gives translations by $a_0\mathbb Z^4$ only.

## 3. The bare plus bilinear at two masses (question 3)

The question was: do the words with the bare plus bilinear times $Z$, minus its mean value, have the same limits at the residual mass $m=a\rho$ and at mass zero? #1628 compares renormalized fields.

**Lemma 3.** *Let $M(f)$ be a gauge-invariant bare stencil of dimension 3, read with ordered letters, with coefficients that are the same at all sites. At mass zero $M(f)$ minus a number is the field of Products (3) for a unique vector $v_N\in V_3$. At positive mass the prescription of Mixed §1 for this vector has the same bare stencil, and beside separated fields it subtracts only
a number.*

*Proof.* Three is the lowest dimension. So the coefficient space with top dimension 3 is $V_3$ alone, without derivatives of the profile and without lower fields. Its lift at level $N$ runs through all bare stencils of dimension 3, and the ordered product $\mathcal L_{N,r}$ of Columns (7) is invertible. So $c=a_r^4\mathcal L_{N,r}v_N$ has a unique solution, and Products (3) subtracts only the scalar.
In Mixed the mass degree $p\ge1$ lowers the upper weight of this label to $3-p$. That is below the first field weight, so there is no field projection. If this weight is not negative, only a number is subtracted. Beside separated labels all starting terms and scalars of joint sets vanish (Products §5). $\square$

**Proposition 4.** *Let $X_N(f)$ be $Z_N$ times the plus bilinear minus its mean value. Suppose that along the sequences of A its words at the residual mass converge to those of a field $V$. Then the same holds at mass zero, and conversely.*

*Proof.*

1. *Vectors.* The contact of the bilinear is a number for all links (`plus_contact`), so ordinary and ordered letters differ by a number, at both masses. The factor $\sqrt{1-m}$ of each letter tends to one. By Lemma 3, $X_N$ is the field of the notes with the vector $v_N$, minus its mean value, at both masses.
2. *The vectors are bounded* in the iterated sense, first $N\to\infty$ at a fixed period and then $d\to\infty$. If not, divide $X_N$ by $|v_N|$ along sequences on which it is unbounded. The unit vectors have an iterated limit point $e\ne0$. The words of $X_N$ have finite limits, so the centered field of $e$ vanishes beside all separated words. By Mixed (4) this holds at mass zero, whichever mass one
   starts from. But at mass zero no label of dimension 3 is null: all six are independent in the free limit ([Field equations](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md), Table 1 and Theorem 1). This is a contradiction.
3. *Comparison.* For bounded vectors Mixed (4) bounds the difference of the two words by $E_N\rho$, which tends to zero. The same holds for the mean values, so for the centered fields. $\square$

This is the clause of `MassZero` that the leaf `PlusMass` takes over: `PlusInA` implies `PlusIn0`. It is conditional on #1628.

## 4. Limits of this note

* I read the cited sections and did not derive their estimates again. The steps to check first are the finite-cutoff part of Lemma 1, the count (4), and the use of Translations §3 at a fixed period in (6).
* The fixed-period statements hold for the selected periods. A finite number of small periods is left out in Lemma 1.
* Proposition 2 is about physical words. It says nothing about auxiliary observations, which are tied to the grid.
* No leaf is proved in Lean, no gate is completed and no score changes. A review by another model family is needed.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
