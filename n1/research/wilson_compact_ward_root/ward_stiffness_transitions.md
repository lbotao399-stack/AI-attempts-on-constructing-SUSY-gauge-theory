# Stiffness dependence of the unrestricted signed Ward integrals

Wilson–Majorana B08-wilson, [Issue 15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15), human operator Li Botao, OpenAI Codex. Use the same original Haar cofactor, independent histories and normalization as in [the Wilson-action shell theorem](ward_action_shells.md). In particular $P_\beta(m)$ denotes the **undivided** physical numerator, including both Wilson weights. Differentiating this quantity with respect to stiffness keeps the bare mass, all bare source factors, and the physical clock fixed. The subtraction of the vacuum response needed for derivatives of a vacuum-normalized reading is a different operation.

## Signed Wilson-energy moments at the prescribed stiffness

At an even period $N$ put $V=N^4$ and $B=24V$, the maximum of the sum $E$ of the two histories' Wilson deficits. The center change on both histories sends $E$ to $B-E$ while preserving the Haar numerator mark. At $N=36,42$, for every fixed $\beta>0$ including $4\log N$, the unrestricted integral with the insertion $E^k$ satisfies
$$
 \lim_{k\to\infty}
 \frac{e^{\beta B} k^{9V-1}(-1)^k\partial_\beta^k P_\beta(m)}
      {B^{k+9V-1}(\log k)^2}
 =16 A_N(m)^2 P^{(0)}(m).                                          \tag{1}
$$
The same identity holds for the original denominator with its compact determinant. The positive quantity $A_N$ is the vacuum log residue and $P^{(0)}$ the compact determinant in the raw-row normalization of the shell theorem. At $m=-1/2592$ the right side for the numerator is strictly positive at 36 and strictly negative at 42. At both periods it is positive for the denominator. These are signs of actual integrated current responses for every sufficiently large integer $k$.

Indeed $(-1)^k\partial_\beta^k P_\beta=\int E^k e^{-\beta E}F\,dU\,dU'$. For $a=9V-1$ the signed Haar density at $B-u$, divided by $u^{a-1}(\log(1/u))^2$, tends as $u\downarrow0$ to the right side of (1) divided by $\Gamma(a)$. In the moment integral substitute $u=Bv/k$. The normalized exponential is $e^{\beta Bv/k}$, the power $(1-v/k)^k$ is bounded by $e^{-v}$, and on each fixed $v>0$ these factors tend to $1$ and $e^{-v}$ respectively. On a fixed short endpoint interval the remaining logarithmic factor is bounded after rescaling by a constant times $1+|\log v|^2$. Its product with $v^{a-1}e^{-v}$ is integrable. Outside that interval the contribution after division by $B^k$ decays geometrically. The limiting integral supplies exactly $\Gamma(a)$, also when the density coefficient is zero. Mass-polynomial interpolation gives convergence with one derivative on the cap. In particular the ratio of the two order-$k$ physical responses has the same unique simple mass zero at $N=42$ in the interval $-265250<10^9m<-265247$ for every sufficiently large $k$. At 36 this ratio is positive throughout the cap. The requested tuning uses $k=0$.

The low orders are constrained by four identities at this same physical stiffness. For $k=0,1,\ldots$, put
$$
 b_k=\frac{\beta^k}{k!}(-1)^k\partial_\beta^k P_\beta .
$$
These are signed integrated energy insertions in the original uncut theory. For $j=0,1,2,3$, writing $(k)_j=k!/(k-j)!$ at $k\ge j$ and zero below $j$, one has
$$
 \sum_{\substack{k\ge0\\{\rm insertion\ orders}}}(k)_j b_k
   =\beta^j\int E^j F\,dU\,dU'=0 .                                  \tag{2}
$$
Indeed the series cancels the physical exponential, and $E^j$ has total action-face degree at most three. In every two-history term one history then has at most one action face and its two clover leaves integrate to zero. Compactness gives absolute convergence after multiplication by any fixed polynomial in $k$. The falling factorials span all polynomials of degree at most three.

At $m=-1/2592$, the sequence $b_k$ has **at least four strict sign changes** at both $N=36$ and $N=42$, ignoring zero entries. Otherwise put one real polynomial root between each two successive runs of opposite signs and choose the overall sign so that all its products with $b_k$ are nonnegative. Equation (1) gives strictly nonzero terms eventually. This contradicts (2) for a polynomial of degree at most three. If $P_{4\log36}<0$, the initial term is negative and the eventual terms are positive, hence at least **five** changes are necessary at the first required cutoff. Taking the specific polynomial $(k-1)(k-2)(k-3)/6$ also gives the original physical numerator in terms of physical insertions of orders at least four,
$$
 P_\beta=\sum_{\substack{k\ge4\\{\rm insertion\ orders}}}
               \binom{k-1}{3}b_k .                                    \tag{3}
$$
Thus (1) supplies the eventual sign in this exact series; the intermediate terms are needed to decide the sign of its sum.

## A finite number of transitions on every finite set of periods

Fix any finite collection of admitted periods, retaining the postulated common coupling parameter $K>0$ in $g_N^2=K/\log N$. For the *unrestricted* theory, the common values of $K$ satisfying any fixed first-order polynomial condition on the bare masses and the raw Ward readings form a finite union of points and intervals. This permits existential or universal quantification over masses, comparison of numerator, denominator and their mass derivatives, root uniqueness, a denominator margin, and the simultaneous endpoint signs on that finite collection. All constants specifying the condition are fixed independently of $K$ in this statement.

**Proof.** At each period the raw readings are finite mass polynomials. Each coefficient is a Laplace transform at $z=1/K$ of a compactly supported signed measure in the original action multiplied by $4\log N$. A coefficient of a determinant uses independent histories. Every polynomial in any finite set of these coefficients is another such transform: use independent copies for products, add their scaled energies, and form signed linear combinations for sums. A constant contributes an atom at zero. The nonconstant-energy terms have constructible densities by the same integration of Haar sublevels as in the shell theorem. These densities have finitely many intervals of fixed sign on their whole compact support. The same holds after multiplication by a polynomial in the energy. Possible cancellations to the zero measure are allowed.

For a nonzero such measure with $r$ sign changes in the ordered support, its Laplace transform has at most $r$ real zeros, counted with multiplicity. At $r=0$ its integral is strictly signed. At $r>0$ take a separator $c$ between consecutive opposite signs. Multiplying the measure by $c-E$ removes at least one sign change, including the case of an end atom opposite its adjacent density by taking $c$ at that atom. The derivative of $e^{cz}$ times the transform is $e^{cz}$ times this new transform. Rolle's theorem including multiplicities gives the bound by induction. An identically zero transform contributes the constant sign zero.

Apply real quantifier elimination to the condition, momentarily treating the finitely many mass coefficients as independent scalar parameters. The resulting Boolean combination uses signs of finitely many polynomials in those coefficients. After substituting the original integrals, every such polynomial is identically zero or has only finitely many real zeros by the preceding argument. Removing the latter zeros partitions $z>0$ into intervals of constant truth value, and inversion gives the assertion for $K$. The proof includes polynomials that vanish identically, for example a discriminant from a repeated mass factor. It gives neither a numerical enumeration of transition values nor a bound uniform in the number of periods.

There is a further consequence for the actual simple mass roots. Take the predicate for precisely $j$ simple roots in the cap with nonzero denominator, and separately track endpoint crossings and the number and order of all distinct real roots with their multiplicities and denominator signs. All are finite polynomial mass tests. On each open interval with fixed data the ordered simple interior roots are real analytic by the implicit-function theorem, locally maintaining their rank in the ordered list. For each such root the sign of its derivative in $z$ is the sign of $-(\partial_z P)/(\partial_m P)$ there. Every coefficient of $\partial_z P$ is again a Laplace transform, with the insertion of minus the total scaled energy. Real quantifier elimination can therefore also test each of these derivative signs at each ordered simple root. A further finite subdivision makes every such root strictly monotone or constant. Its total variation on each bounded-mass branch is finite. The compact result places the three actual weak-coupling roots at 39, 42 and 45 on the intervals adjacent to $K=0$ and excludes a cap root at 36 there. Determining which intervals contain the prescribed $K=1$ requires a sign or root calculation in the full signed theory.

[Compact root signs and derivative](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_period_compact_ward_sign.md) · [November physical marker and transported density](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171)
