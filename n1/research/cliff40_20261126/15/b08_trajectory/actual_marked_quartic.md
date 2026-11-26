# The complete first compact quartic with its normalized mass response

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_mass_flow`.
Task: Issue149, Wilson–Majorana B08/C15 interface, continuing PR166.
Main input `aac65b7e7e20d09d761487254c62fb962c06301c`;
PR166 input `fe36a1e907970591eebf7bf74ef593c8575279b0`.

**Result.** The actual normalized first compact Wilson law already has enough
spatial mixing to bound the previously unpriced connected three-observable
mass insertion. Equations (18) and (23) below prove respectively a complete
original-source fourth-degree mass bound and a `g^2` bound for its pure retained
Majorana coefficient. All compact complementary fields are included. The
result is uniform in finite volume on the existing actual-law domain.
It does not prove an all-degree or repeated-scale input theorem.

## 1. Immutable supplier and unchanged physical law

All five mathematical inputs below are read at
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b` (PR53):

| Name | Repository path | Git blob |
|---|---|---|
| Replica theorem | `n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md` | `c9db9cd7a42cb2d58c61f27532d07cdc54209645` |
| Actual law | `n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md` | `6acfb3b93f7eb81027cc1a3a44627203b7ce51e5` |
| Complete quartic | `n1/research/stage40_followup_20261124/quartic/complete_compact_quartic.md` | `c428aceae088a078e41fa41fa555a8aead83b132` |
| Complete source atoms | `n1/research/stage40_followup_20261124/compact/global_compact_sources_and_surgery.md` | `e41927593f558cfb36b433cc26692d759b018342` |
| Complete inverse atoms | `n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md` | `26922ad399eb3af3e6b6218646b56d5688234a32` |

Their hypotheses and constants are retained. In particular the normalized
81-path gauge kernel, forest Majorana average, all compact fine links,
thermal seam, lifted Pfaffian and all 80 orbit Haar variables per cell remain.
This is the actual first-block conditional law of the complete quartic paper,
not a positive approximation to the physical retained-Pfaffian integral:

\[
 d\mu_{\rm av}(U\mid\bar U)=
 \frac{e^{-S_W(U)/g^2}\prod_{\bar e}K(\bar U_{\bar e}\mid U)
                    \mathcal W_f(U)\,dH(U)}
 {\int e^{-S_W(U)/g^2}\prod_{\bar e}K(\bar U_{\bar e}\mid U)
                    \mathcal W_f(U)\,dH(U)},
 \qquad
 \mathcal W_f=\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C},
 \quad L=D_W(U,m)+Q^\dagger Q,\quad G=L^{-1}.
 \tag{1}
\]

Use its original positive coupling/curvature rectangle and
`|m| <= 1/2592`. In particular its actual replica connectivity parameter
obeys `mathcal S_kappa <= 1/4`. Its fixed finite whitening matrix, support
exponent and coefficient radius are `T_N`, `a`, `s`; its range and ball
count are `R_N`, `b_N`. The definition of `kappa` in that paper gives
`kappa <= a/16`. These constants are independent of volume.
No estimate from the different raw centered-path block is substituted.

The complete quadratic Grassmann expression and its original-source map
are those of the complete quartic theorem:

\[
 q_2=-\frac12\chi^TC(3I-3QGQ^\dagger)\chi
       +\sqrt3\,\eta^TFGQ^\dagger\chi
       -\frac12\eta^TFGC^{-1}F^T\eta .
 \tag{2}
\]

Here `F(U,Omega)` retains every original orbit endpoint rotation. Expectation
below means `mu_av tensor dH(Omega)`. The scalar normalized source density
is exactly `E exp(q_2)` with constant coefficient one. Its logarithm is the
full finite exterior logarithm; no fermion degree is deleted.

## 2. All mass marks and their deterministic atom norms

The source atoms write `q_2 = sum_Y q_Y` with complete connected supports,
all actual marked endpoints, and

\[
 \sup_x\sum_{Y\ni x}e^{a|Y|}\|q_Y\|_{h,r_\eta}\le J_2.
 \tag{3}
\]

The coefficient norm sums every exterior coefficient with the original
positive retained radius `h` and source radius `r_eta`. The notation
`row(G)` and `root(G)` means exactly the compact coefficient norms of the
inverse-atom supplier. These finite constants control the full matrix.

At fixed bare gauge and coarse connection, `Q` and `F` are independent of
`m`. Consequently

\[
 \begin{aligned}
 \partial_m G&=-G^2,\\
 \partial_m q_2
 &=-\frac32\chi^TCQG^2Q^\dagger\chi
   -\sqrt3\,\eta^TFG^2Q^\dagger\chi
   +\frac12\eta^TFG^2C^{-1}F^T\eta,\\
 \partial_m\log\mathcal W_f&=\frac12\operatorname{Tr}G.
 \end{aligned}
 \tag{4}
\]

The last trace is the complete normalized-law score before centering; it
cannot be replaced by its mean or by an absolute extensive bound.
Denote the rooted atom norm of the full derivative in (4) by
`J_{partial_m q_2}` and that of the complete scalar score by
`J_{partial_m log mathcal W_f}`. Products of the existing complete inverse
atoms give the explicit bounds

\[
 \begin{aligned}
 J_{\partial_m q_2}\le{}&
 72h^2\,243e^{162a}
 [2\operatorname{root}(G)\operatorname{row}(G)
       +2\operatorname{row}(G)^2]\\
 &+144\sqrt3\,h r_\eta e^{3s}\,9e^{81a}
 [2\operatorname{root}(G)\operatorname{row}(G)
       +\operatorname{row}(G)^2]\\
 &+144r_\eta^2e^{6s}\operatorname{root}(G)\operatorname{row}(G),\\
 J_{\partial_m\log\mathcal W_f}
 &\le6\operatorname{root}(G).
 \end{aligned}
 \tag{5}
\]

To verify the constants, the source supplier gives
`row(Q), root(Q), row(Q^dagger), root(Q^dagger) <= 9 exp(81a)`.
Thus `root(G^2) <= 2 root(G) row(G)` and
`row(G^2) <= row(G)^2`. Multiplication by both averages and the factor three
costs `243 exp(162a)`, with the two possible rooted average factors
contributing the displayed `2 row(G)^2`. One average gives
`9 exp(81a)`. The full spin/color coefficient sums are `72,144,72`, exactly
as in (2); the trace is one half of all twelve diagonal components.
The source factors `exp(3s)` and `exp(6s)` are unchanged.

## 3. An actual connected triple from all three covariance cuts

For three even exterior polynomials `f,h,k` define their connected triple
by its exact algebraic expression

\[
 \begin{aligned}
 &\mathbb E(fhk)-\mathbb E(fh)\mathbb E k
 -\mathbb E(fk)\mathbb E h-\mathbb E(hk)\mathbb E f
 +2\mathbb E f\mathbb E h\mathbb E k\\
 &\qquad=\operatorname{Cov}
       (f,(h-\mathbb E h)(k-\mathbb E k)).
 \end{aligned}
 \tag{6}
\]

The two other identities are obtained by choosing `h` or `k` as the first
argument. No complex conjugation occurs. Even exterior polynomials commute,
so (6) also holds before any exterior coefficient is selected.

Suppose `f,h,k` have finite expanded supports and respective coefficient
norms. The replica theorem, equation (5), gives covariance by one half
of the sum of the two deterministic oscillations times their connection
probability. The oscillation of `f` at one support coordinate is at most
`2 ||f||`; that of the centered product in (6) is at most

\[
 4\|h\|\|k\|
  [\mathbf1_{i\in X_h}+\mathbf1_{i\in X_k}].
 \tag{7}
\]

The actual connection bound is
`P(i connected j) <= (4/3) exp(-kappa dist(i,j))`.
It follows that each of the three covariance cuts bounds the norm of (6)
by `16/3` times the product of the three norms and the corresponding two
sums of exponential connection weights. This statement includes the
independent orbit Haar coordinates: their components are singletons and
supply the retained overlap terms.

For three complete atoms on fine supports `Y,Z,W`, choose one site in each
support. Call these anchor sites `y,z,w` solely to perform the sums.
An expanded support lies within `R_N+2` of its original connected support;
its cardinality is at most `5 b_N` times the original cardinality.
The triangle inequality bounds each connection weight, for example, by

\[
 e^{-\kappa\operatorname{dist}(i,j)}
 \le e^{\kappa(|Y|+|Z|+2R_N+4)}
                         e^{-\kappa\operatorname{dist}(y,z)}.
 \tag{8}
\]

For three anchor distances arrange their values increasingly. Their
minimum connecting-tree length is the sum of the two smallest distances.
The cut through the vertex opposite the shortest edge has two distances
at least the middle distance. Twice the middle distance is at least the
minimum connecting-tree length. Therefore the minimum of the three sums
of two exponential weights is at most twice the exponential with rate
`kappa/2` times that minimum tree length. This proves

\[
 \begin{aligned}
 \|\mathbb E[(f-\mathbb E f)(h-\mathbb E h)(k-\mathbb E k)]\|
 \le{}&\frac{32}{3}(5b_N)^3 |Y||Z||W|
          e^{\kappa(|Y|+|Z|+|W|+2R_N+4)}\\
 &\quad\times\|f\|\|h\|\|k\|
    \sum_{\text{three trees on }y,z,w}
             \prod_{(u,v)\text{ in tree}}
                     e^{-\kappa\operatorname{dist}(u,v)/2}.
 \end{aligned}
 \tag{9}
\]

The sum over the three trees only increases the bound: the minimum-length
tree is one of them. Equation (9) has two spatial connections and includes
all three possible orderings of the observables. Applying just one cut
would not supply a sum over all possible locations of the score.

## 4. Rooted complete original-source mass response

Use exactly the marked fourth-degree norm of the complete quartic supplier:
all spin/color and retained/original-source choices, with a monomial included
at a fixed root whenever any of its four actual endpoints is that root,
and the exponential of its minimum connecting-tree length. This is the
inherited minimum number of fine lattice edges in a connected tree
containing the actual endpoints, with intermediate fine vertices allowed;
it is not the pairwise-endpoint minimum spanning tree. The three-anchor
minimum spanning tree used in (9) is only a connected network that bounds
this endpoint length from above. Choose

\[
                         0<\nu<\kappa/2.
 \tag{10}
\]

The supplier's `kappa <= a/16` makes `a-kappa-nu` strictly positive.
Write the existing lattice sums explicitly:

\[
 S_{\kappa/2-\nu}
 =\left(\frac{1+e^{-(\kappa/2-\nu)}}
              {1-e^{-(\kappa/2-\nu)}}\right)^4,
 \qquad
 T_{\kappa-\nu}
 =5\left(\frac{1+e^{-(\kappa-\nu)}}
               {1-e^{-(\kappa-\nu)}}\right)^4.
 \tag{11}
\]

Periodizing can only decrease these cover sums. After inserting the marked
weight, a network through the three supports and anchor tree bounds the
four external endpoint tree. Thus the extra weight costs at most
`exp(nu (|Y|+|Z|+|W|))` on the atoms and subtracts `nu` from each tree-edge
rate in (9). Each support cardinality is paid by

\[
 |Y|e^{(\kappa+\nu)|Y|}
 \le \frac{e^{a|Y|}}{a-\kappa-\nu}.
 \tag{12}
\]

Root the first source atom at the fixed external root; choose a deterministic
anchor for the other two atoms. The rooted atom bounds sum each family at
that anchor, and each of the three trees has exactly two free anchor sums.
They cost `S_{kappa/2-nu}^2`. Consequently the rooted sum of the complete
score triples, with the first source atom rooted, is bounded by

\[
 \frac{4000 b_N^3 e^{2\kappa(R_N+2)}
                   S_{\kappa/2-\nu}^{\,2}}
      {(a-\kappa-\nu)^3}
                 J_2^2 J_{\partial_m\log\mathcal W_f}.
 \tag{13}
\]

Here `4000 = (32/3) times 125 times 3`. The score is not replaced by a
finite number of chosen diagonal entries: all of its support atoms and
all of its trace are summed using the second tree connection.

The exact fourth degree of the negative logarithm is

\[
 [-\log\mathbb E e^{q_2}]_4
                    =-\frac12\operatorname{Cov}(q_2,q_2).
 \tag{14}
\]

Differentiating the actual normalized compact law at fixed original gauge
coordinates gives

\[
 \begin{aligned}
 \partial_m[-\log\mathbb E e^{q_2}]_4
 ={}&-\operatorname{Cov}(\partial_m q_2,q_2)\\
 &-\frac12\mathbb E\left[
 (q_2-\mathbb E q_2)^2
 \left(\frac12\operatorname{Tr}G
             -\mathbb E\frac12\operatorname{Tr}G\right)\right].
 \end{aligned}
 \tag{15}
\]

The mass-dependent stationary coordinate and whitening matrix are not frozen
in deriving this identity: differentiation is performed before that exact
change of variables, and the replica estimates are then applied at the
chosen mass. Hence no coordinate-Jacobian or boundary derivative is lost.

For the first covariance in (15), the proof of equation (15) in the complete
quartic supplier applies to the two different complete atom families. Since
there is no factor `1/2` and the external root can belong to either family,
its bound is

\[
 \frac{80}{3}
 \frac{b_N^2 e^{2\nu(R_N+2)}T_{\kappa-\nu}}{a-\nu}
                          J_2 J_{\partial_m q_2}.
 \tag{16}
\]

In the second term of (15), rooting a marked endpoint in either of the two
source atoms cancels its factor `1/2`. Equation (13) therefore applies
without another multiplicity. Combining the two terms proves

\[
 \boxed{\begin{aligned}
 \bigl\|\partial_m[-\log\mathbb E e^{q_2}]_4\bigr\|_{
            \nu,\mathrm{root};h,r_\eta}
 \le{}&\frac{80}{3}
 \frac{b_N^2e^{2\nu(R_N+2)}T_{\kappa-\nu}}{a-\nu}
                  J_2 J_{\partial_m q_2}\\
 &+\frac{4000 b_N^3e^{2\kappa(R_N+2)}
                    S_{\kappa/2-\nu}^{\,2}}
             {(a-\kappa-\nu)^3}
                  J_2^2 J_{\partial_m\log\mathcal W_f}.
 \end{aligned}}
 \tag{18}
\]

Every constant on the right is an explicit constant of the already proved
actual first-block law or of (5). In particular the bound has no factor of
the number of fine or coarse sites. Its lack of a `g^2` prefactor is
intentional: independent forest orbit integrations can produce original
source fourth-degree coefficients even at zero gauge fluctuation.

## 5. A `g^2` bound for the full retained four-gluino response

At zero original sources the atoms in (2), (4), and the scalar score depend
only on gauge variables. Retain all twelve spin/color coordinates and every
retained position. Their compact coefficient radius `s` bounds each of the
three Pauli-coordinate derivatives by the atom norm divided by `s`.
A Euclidean unit Pauli direction therefore costs at most `sqrt(3)/s`.
The exact finite whitening has column norm at most `B_T`, so

\[
 \|\partial_{\phi_i}f_Y\|
       \le g\,\frac{\sqrt3 B_T}{s}\|f_Y\|
                          \mathbf1_{i\in X_Y}.
 \tag{19}
\]

This holds on every real hybrid configuration, including coordinates outside
the principal logarithm domain; the compact coefficient theorem's additive
Duhamel continuation explicitly supplies that domain. The same statement
holds for each complete derivative atom and score atom.

The replica theorem's smooth covariance bound, with
`mathcal S_kappa <= 1/4`, has coefficient
`sqrt(32 B)/(t sqrt(3))` and edge rate `kappa/2`. Apply it also to each
centered product in (6). Its derivative costs twice the sum of the two
factor derivative bounds. Optimizing the same three cuts now gives
`kappa/4` on the anchor tree. This is a second rate loss, not the `kappa/2`
rate of the bounded-oscillation calculation.

Let `J_{2,chi}` and `J_{partial_m q_2,chi}` be (3) and (5) with original
sources set to zero; explicitly they are just the respective first terms.
For

\[
                              0<\nu<\kappa/4,
 \tag{20}
\]

the direct differentiated pair and the score triple obey respectively

\[
 \frac{150\sqrt{32B}}{t\sqrt3}\,
 \frac{B_T^2 b_N^2e^{\kappa(R_N+2)}S_{\kappa/2-\nu}}
       {s^2(a-\kappa/2-\nu)^2}
                    g^2J_{2,\chi}J_{\partial_m q_2,\chi},
 \tag{21}
\]

\[
 \frac{4500\sqrt{32B}}{t\sqrt3}\,
 \frac{B_T^2 b_N^3e^{\kappa(R_N+2)}S_{\kappa/4-\nu}^{\,2}}
       {s^2(a-\kappa/2-\nu)^3}
             g^2J_{2,\chi}^{\,2}J_{\partial_m\log\mathcal W_f}.
 \tag{22}
\]

For (21), two root placements give the factor
`2 times (5 b_N)^2 times 3 B_T^2/s^2 = 150 b_N^2 B_T^2/s^2`.
For (22), the three covariance cuts and their minimum give the coefficient
four, the three anchor trees give three, and the support counts give
`(5 b_N)^3`; the derivative factor is `3 B_T^2/s^2`. Their product is
`4500 b_N^3 B_T^2/s^2`. The factor `1/2` in (15) again cancels the two
possible source-atom root placements. Thus

\[
 \boxed{\|\partial_m\mathcal V_4\|_{
                   \nu,\mathrm{root};h}
             \le \text{the right side of (21)}
                   +\text{the right side of (22)}.}
 \tag{23}
\]

This is the entire retained fourth-degree coefficient in the rooted
exterior coefficient norm, with the factor `h^4` on each monomial. It is
not the differently normalized four-row norm in equation (10) of the
complete quartic supplier. No conversion between those two norms is used
here. All retained spin/color and position coefficients enter the sum;
no selected contraction or retained integration is substituted.

## 6. Scope, checks, and remaining B08 estimate

The new inference is (9) and its application to the full score in (15).
It supplies the actual marked quartic that the PR164 audit at
`c3085e621cdbabf77a9966a3fa21bb3af83e53e6` identified as missing. The
complete finite polynomial, higher fermion degrees, coarse gauge density,
normalizers and physical sources remain unchanged. The estimates bound a
specified coefficient and its derivative; they do not replace that polynomial
by its fourth degree.

The accompanying exact checker tests the normalized mass derivative with
all generators in a finite exterior-algebra fixture, the connected triple
identity and all three covariance cuts, the tree-rate inequality, and the
constant arithmetic. Omitting the score covariance or original-source
contact is detected. These finite tests do not prove the analytic spatial
estimates; sections 3–5 supply those arguments.

The physical terminal normalization still includes the complete retained
Pfaffian, whose sign is not inferred from (1). Later interacting input laws
still need their own same-law spatial suppliers. Bounds at fourth degree,
even together with the first-step quadratic mass bound, do not bound all
higher generated interactions or their mass response. The fixed-output
Ward slope and endpoint signs along the repeated history therefore remain
unproved. No B08 completion or new construction point is asserted.
