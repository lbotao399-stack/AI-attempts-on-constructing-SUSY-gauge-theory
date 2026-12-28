# A Gram determinant for arbitrarily many projected slots of one chirality

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Compression §§1–3](critical_compression_dec28.md)
  **6edc10382176e85ec733d771383ed4fd739c6afe**.
* [Defect (1)](critical_defect_dec28.md)
  **2f4ac0f231810610220c408b37a45c2804b0dd13**.
* [Signed (1)–(3)](critical_signed_dec28.md)
  **7336348d8b9a35695529a643f3b3550a970b9b70**.
* [Line Law (1)](../overlap_adjoint_20261205/overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Distinct §§1–2](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-native-distinct-quaternion-mass-probe-moment-and-scalar-obstruction-dec28.md)
  **3ea3a46a3dd9aaa43a86d812b9eb043d5a35fb78**.

## 1. Same-chirality insertion into the occupied output

Keep the definitions of Compression and Signed. In this note
$u_1,\ldots,u_k$ have a common chirality $\sigma$ and annihilate
the kernel, that is $u_j\Pi=0$. Allow repetitions. Their ket
$\mathcal W_s(u_1,\ldots,u_k)$ retains the **whole original output**
on all the other slots. If the column rank of $B\Pi$ is deficient
then this ket vanishes, since even with these rows the compulsory
form cannot be filled. We have $\Lambda=0$ there. Otherwise
$\Lambda\ge\kappa>0$ and
$$
 \frac{\|\mathcal W_s(u_1,\ldots,u_k)\|^2}{\Lambda^2}
  = \det_{1\le i,j\le k}
       \left(\frac{\langle\mathcal W_s(u_i),\mathcal W_s(u_j)\rangle}
                         {\Lambda^2}\right)
  \le\prod_{i=1}^k\frac{\|\mathcal W_s(u_i)\|^2}{\Lambda^2}.          \tag{1}
$$
The assertion is at one draw. No new integration against a
normalized conditional vacuum is involved.

Use the frame of Compression §2. The $2r$ leading coordinates are
compulsory, with norm factor $\kappa$. After removing these coordinates
write $A=\sum_{c>0} A_c(h,h)$ and $\Xi=\exp_\wedge A$.
The $u_i$ cannot contract with one another, so the surviving
ket on the remaining coordinates is, up to the common base
factor and an order sign,
$$
    w_1\wedge\cdots\wedge w_k\wedge\Xi,\qquad
    w_i=u_i K C^{-1} h^T .
$$
Each $w_i$ belongs to the same output chirality $-\sigma$.
This formula follows by extracting the $k$ new coordinates in
the exterior exponential. Any contraction into a leading output
coordinate wedges to zero.

By singular value decomposition of the mixed block, choose
orthonormal bases $(a_j)$ of chirality $-\sigma$ and $(b_j)$ of
chirality $\sigma$ with
$$
     \Xi=\prod_j (1+\lambda_j a_j\wedge b_j).
$$
Here the product uses paired singular directions of the rectangular
block and $\lambda_j=0$ in formulas on any surplus $a_j$. This
basis change is a Hilbert norm computation alone and need not
preserve the paired line signs. Distinct increasing monomials
$a_I$ give mutually orthogonal $a_I\wedge\Xi$, since the occupied
$a$ indices in excess of the occupied $b$ indices recover $I$ in
each coordinate. Their squared norms divided by $\|\Xi\|^2$ are
$\prod_{i\in I}(1+\lambda_i^2)^{-1}$. Therefore the normalized
squared norm for the $w$ list is the ordinary exterior Gram
determinant with weights $(1+\lambda_i^2)^{-1}$ on the $a$ coordinates.
For one row the polarized Gram in that metric is precisely the
matrix of single insertions in (1), since $\Lambda=\kappa\|\Xi\|$.
This proves the equality including overfull lists. Hadamard's
inequality gives the bound.

## 2. Two arbitrary positive assignments on the same side

For any two rows $u,v$ of a common chirality,
$$
 \sum_{c,d>0}\|\mathcal W_s(u E_c,v E_d)\|
                       \le 2\|u\|\|v\|\,M .                         \tag{2}
$$
Indeed on the full-column stratum (1) bounds each summand by
the product of the two singleton norms divided by $\Lambda$.
Now use Signed (3) twice and $E^2=2\Lambda M$ in Signed (2).
The deficient stratum was handled first. There is no exclusion
of $c=d$ and no absolute value after adding different heights.
For two actual rows of $B$ or $F$, or one of each, this gives
an integrated cost $P_N$ by Defect (1). With both rows from the
comparison $T$, it gives $C x^\eta$. These conclusions require
no assumptions about the remaining unprojected output slots,
in particular no limit on how many positive pairs they carry.
They also hold for bounded coefficient combinations within each
chirality or a row of the stated length bound.

## 3. Exactly which complete moments suffice at higher order

Fix the same sign $\sigma$. For $j\ge0$ let $M_j$ be the sum of
$P_s(I)$ over all subsets $I$ of $j$ distinct microscopic lines
of this sign in a complete paired frame, $M_0=\Lambda$. Then for
any $k\ge1$ and chiral rows $u_i$ of that sign, writing
$p=\lfloor k/2\rfloor$, $p'=\lceil k/2\rceil$, we have
$$
 \sum_{c_1,\ldots,c_k>0}
  \|\mathcal W_s(u_1E_{c_1},\ldots,u_kE_{c_k})\|
 \le \sqrt{k!(k+1)}\left(\prod_i\|u_i\|\right)
                       \sqrt{M_p M_{p'}}.                           \tag{3}
$$
In particular the first required new positive moment beyond
Signed (2) is $M_2$, at three independently specified positions.

For the proof take the full-column stratum. Let $G$ be the
singleton Gram matrix on **all complex coordinates** of the
positive microscopic space of sign $\sigma$, divided by
$\Lambda^2$ as in (1). Only here $G$ denotes this Gram matrix.
Use a paired frame splitting off the kernel. Put $m_j$ equal to
the sum defining $M_j$ restricted to positive microscopic lines.
Then
$$
 \Lambda^2\det(1+tG)=\left(\sum_j m_j t^j\right)^2.                 \tag{4}
$$
Indeed the coefficient of degree $j$ on the left is the sum of
squared ket norms over subsets of $j$ individual positive complex
coordinates by (1) and the principal-minor expansion. The square
law of Line Law (1) applied to the output and all the additional
positive lines with strengths one and $t$ respectively gives
the right side, allowing both coordinates on a line. The
unrestricted $M_j$ is invariant under the choice of complete
paired frame by extracting degree $j$ in the symplectic
exponential in Compression §2. Hence $m_j\le M_j$ by positivity.

Every positive eigenvalue of $G$ has even multiplicity by (4),
since the roots on the right have even multiplicity. Thus
$m_j/\Lambda$ is the $j$th elementary symmetric polynomial in
the positive eigenvalues counted at half multiplicity, by the
positive constant term. In particular
$m_i m_{k-i}\le m_p m_{p'}$. To see this term by term expand the
two elementary symmetric polynomials. For a monomial with $l$
doubled variables the multiplicity is
$\binom{k-2l}{i-l}$, maximized at the middle choices, with
impossible choices counted as zero.

Finally expand the multilinear ket as an ordered $k$-tensor on
the positive microscopic coordinates. On summing projected norm
bounds over $(c_1,\ldots,c_k)$, Cauchy and orthogonality as in
Signed (3) cost at most $\prod_i\|u_i\|$ times the Hilbert norm
of this tensor, with the output coefficients included. Its squared
norm is $k!$ times the degree $k$ coefficient in (4), since repeated
individual coordinates vanish by alternation. Bounding the
$k+1$ products by the middle product proves (3). When the output
cannot carry the kernel, the left side vanishes as before and the
undivided inequality still holds.

For example, at a fixed reference a bound $q^j[M_j]\le C_j$
through $p'$ would give integrated variation at most $C x^{k\eta/2}$
on $k$ comparison rows by (3) and Cauchy. The needed higher
moments have **not** been assumed in (1)–(3). Distinct §2 explains
the scalar obstruction to simply iterating the one-line propagation.
The next argument uses only $M_1$ to treat two projected actual
rows. The independent signs case lacks the zero mutual contraction
used in (1), so a conclusion for two arbitrarily chosen opposite
slots in a longer word would require a separate proof.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
