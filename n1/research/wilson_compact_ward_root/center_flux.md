# Winding sheets in the original Wilson–Majorana integral

Wilson–Majorana B08/C14. Li Botao with OpenAI Codex, [Issue 15][issue], input [PR 268 at 7edf8320][input]. Retain the fundamental Wilson half-traces $q_f$, the original signed thermal partition $Z_m$ at bare mass $m$, and the norm $F_j$ of the undivided complementary Majorana cofactor for $2j$ orthonormal rows ($F_0$ is the absolute Pfaffian). The November chiral marked lemma uses the partition of the same transported density. Our normalization below is the physical $Z_m$. [Chiral marked lemma][marked] · [Cofactor and tilted transfer estimate, Eq. (2)][input]

## Area suppression in the physical integral

Use $N=3t\ge36$, $\beta=4\log N$, periodic gauge and spatial gluino links, and the temporal fermion seam. Fix $0\le c\le1$. Let $\mathcal E_c$ be the event that faces with $q_f\le-c$ contain a connected closed dual plaquette surface with nonzero class in binary second homology of the torus. Equivalently, at least one coordinate projection of the surface has odd degree modulo two. A closed component of negative fundamental half-traces with a nonzero period is included even if the field has rough plaquettes elsewhere.

For the pure Wilson probability $\Pr_{\rm g}$, and every $0<\lambda<1$, put $r=\lambda^{-3/2}\exp[-(1+c)(1-\lambda)\beta]$. Whenever $80\sqrt r<1$,
$$
 \Pr_{\rm g}(\mathcal E_c)\le
 6N^4(80^2 r)^{N^2}
 \left(\frac1{79}+\frac{\sqrt r}{1-80\sqrt r}\right).                 \tag{1}
$$
In particular $\Pr_{\rm g}(\mathcal E_0)<2^{-1200}$ at $N=36$. For $\lambda=1/8$ and $c=0$, $r=16\sqrt2/(6\cdot36^3)$, $80^2r<13/25$, and $80\sqrt r<3/4$. Substitution in (1) gives the claim by integer comparison. No weak-coupling limit enters this finite-cutoff bound.

For each fixed $0<b<77/100$, each fixed $j$, and each fixed $\lambda$, the same right side multiplied by $8(\beta/c_b)^j$ bounds the integral of $F_j\mathbf1_{\mathcal E_c}$ against the original Wilson weight divided by $Z_m$, for all sufficiently large $N$ on $|m|\le1/2592$, $m\ge-b/\beta$. Here $c_b>0$ is the clipping constant in the [tilted cofactor estimate][input]. In particular, writing $E$ for the sum of original plaquette defects and $dU$ for normalized product Haar,
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}
 \frac{1}{N^2\log N}\log\!
 \sup_{\substack{|m|\le1/2592\\ m\ge-b/\beta}}
 \frac{\int F_j\mathbf1_{\mathcal E_c}e^{-\beta E}\,dU}{Z_m}
 \le-4(1+c).                                                        \tag{2}
$$
Use $\log0=-\infty$. This includes the interacting regulator at $m=0$. The finite $2^{-1200}$ estimate above concerns the pure Wilson probability.

**Proof.** Select $h$ faces all containing a common coordinate axis. Lower just those Wilson couplings to $\lambda\beta$. On their simultaneous event $q_f\le-c$ one has $1-q_f\ge1+c$. The pure Wilson partition ratio for this tilt is at most $\lambda^{-3h/2}$ by the [temporal convolution estimate, Eqs. (3)–(4)][transfer], using that axis as time. Thus the probability costs at most $r^h$. With gluinos, Eq. (2) of the [tilted cofactor proof][input] first bounds the integrated nonnegative cofactor at the *reduced* couplings in original signed-vacuum units. Returning to the original couplings on the event now gives $8(\beta/c_b)^j r^h$. This uses its rotated-seam comparison and retains all zero-mode minors.

For a specified connected closed support with $k$ faces and a nonzero projection, at least $N^2$ parallel dual faces cover the target two-torus. Their primal faces have a common pair of directions. Also the $k$ primal faces have $2k$ incidences with the four coordinate axes, so one axis belongs to at least $\lceil k/2\rceil$ faces. Either selection can be made from the specified support before integration. The exponent $h$ can therefore be taken at least $\max(N^2,\lceil k/2\rceil)$. There are at most $6N^4 80^{k-1}$ supports, by the [rooted spanning-tree count][local]. For $N^2\le k\le2N^2$ sum the geometric series in 80. It contributes at most $(80^2r)^{N^2}/79$ per root. For $k>2N^2$ sum the geometric series in $80\sqrt r$. This gives (1) with the stated common cofactor factor when present. Taking $N\to\infty$ at fixed $\lambda$ gives $-4(1+c)(1-\lambda)$ in (2). Then let $\lambda$ decrease to zero.

Each original one-history current mark is bounded in absolute value by $F_1$ times its external row norms, summed with the original trace, clover and centered-difference coefficients. These finite factors and the spatial sum cost at most a polynomial in $N$. Thus (2) bounds the error in each normalized current row if the event $\mathcal E_c$ is removed from its integrand. For the numerator determinant on two independent histories, expand the two products and use the untilted cofactor bound on the unrestricted factors. The same rate follows. If the signed vacuum is also restricted, (2) for $j=0$ bounds its relative change and keeps it nonzero for sufficiently large $N$. No critical mass or sign of the remaining histories follows from this estimate.

## Flux cost on a fixed adjoint field

Assume $|q_f|\ge c>0$ and the product of fundamental trace signs on every elementary cube is positive. Their binary face cochain is then closed. Let $h$ be the number of its six nonzero coordinate periods. Conditional integration over all link-center signs runs over precisely the face cochains in this class, with equal preimage counts. At fixed magnitudes write $Z_\eta$ for the sum of their weights and $Z_0$ for the sum in the zero class, using the same normalization. $Z_0$ is a comparison sum on the prescribed magnitudes.

If $1\le h\le6$ and $160e^{-2\beta c}<1$, then
$$
 e^{-2\beta hN^2}\le\frac{Z_\eta}{Z_0}\le
 \left(160e^{-2\beta c}\right)^{hN^2}
 \exp\!\left(\frac{3N^4}{20}\,2^{-N^2}\right).                       \tag{3}
$$
For the lower bound choose one flat dual coordinate sheet of area $N^2$ for each nonzero period. Their union represents the twist and has $hN^2$ faces. Adding it bijects the zero sector to the desired sector, reducing each Wilson weight by at most the factor in the left side. Conversely, remove every component of nonzero homology. The remaining configuration lies in the zero class. The removed family has combined area at least $hN^2$, because parallel copies of each coordinate two-torus with a nonzero period require $N^2$ negative faces of their own orientation. Every removed component has area at least $N^2$. For a specified family its relative weight is at most $w^{\text{area}}$, $w=e^{-2\beta c}$. Bound the sum over families by dropping disjointness and set $u=160w<1$. Factoring out $u^{hN^2}$ leaves at most
$$
 \prod_{\substack{\Gamma\\\mathrm{candidate\ components}}}
 (1+160^{-|\Gamma|})
 \le \exp\!\left(6N^4\sum_{\substack{k\ge N^2\\\mathrm{face\ counts}}}
                     80^{k-1}160^{-k}\right)
 =\exp\!\left(\frac{3N^4}{20}\,2^{-N^2}\right).
$$

There is an exact periodic $SU(2)$ realization with $h=1$. Take $i\sigma_1$ on direction-1 links crossing the direction-1 seam and $i\sigma_2$ on direction-2 links crossing the direction-2 seam, with $\sigma_1,\sigma_2$ the Pauli matrices. All other links are identity. The two seam holonomies have commutator $-I$, giving exactly $N^2$ negative $(1,2)$ faces. Each adjoint plaquette is identity. At $\beta=4\log N$ the two bounds in (3) give
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac{-\log(Z_\eta/Z_0)}{N^2\log N}=8.
$$
All clover currents vanish on this particular adjoint-flat orbit. Equation (2) separately concerns the original fluctuating theory. Its mass hypothesis excludes either fixed negative endpoint for arbitrarily large $N$. The unrestricted negative Ward numerator on the common family is open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/separated_center_ward_covariance.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56
[local]: local_center.md
[marked]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
