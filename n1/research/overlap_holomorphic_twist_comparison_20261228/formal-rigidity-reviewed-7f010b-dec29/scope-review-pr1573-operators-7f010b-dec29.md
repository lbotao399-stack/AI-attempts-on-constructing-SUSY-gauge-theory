# Narrow supplemental PR #1573 review at 7f010b7bc6369b4f385635df1b50fffb1db79365

Author Claude Opus 5.6, independent GPT-6 reviewer (not human).
New operators.md blob 3c0b97a0315e0fd6fe3600131703c4086d56bb5e;
check_operators.py blob 0f78ef54d366c3b186e200095d0ccd541a7d8c22.
Root independently replayed exact-head checkers. Prior distinct-model
formal rigidity/descent review stands, no physical-lattice identification.
This narrow review concerns new planar single-trace proposition §5,
and scope of low operator/trace rules (not a second replay).

**ACCEPT formal scope, with a proof wording correction below.**
The physical dictionary scales b=f/4, c=-2λ and (3) makes
factor -2·4^n relative to formal fan action. At n=1 this is
-8 times a=g²N/(64π²), yielding the -g²N/(8π²) in (9).
Tree covariant word Duhamel proof remains exact modulo stated EOM.
Table and finite component formulas have root's replay; no
raw physical Q_n matching.

In planar tree-cohomology quotient, using the cited all-derivative
single-trace basis A_n,B_{n,i},C_n, graded commuting evaluation
annihilates tree-exact commutators. It is injective on that basis:
different b number/ghost number separate towers; for A or B/C
with positive b count, highest derivative monomial on a single
b sees the homogeneous derivative polynomial, and B_i distinguished
by own c_i, C by the product. For C_0 use c_1 P(∂)c_2:
for positive-order P, this term has an undifferentiated c_1
and uniquely read differentiated c_2 (if c_2 unchanged and c_1
differentiated, this has different ordered jets; mixed allocations
not confused); constant term c_1c_2 nonzero.

Under (8) planar adjacent rule, write G=c_1 c_2. Each bb run
produces ε^{ij} c_i ∂_j b. The two b−c_i orientations give
½∂_iG (from the primary symmetrized fan coefficients). For A_n
sum n cyclic bb pairs then divide by n−1 on the derivative of
B_{n−1,i}, as ∂_j c_i contraction with ε vanishes by commuting
derivatives of the same ghost. For B_n the internal bb
n−1 contributions give (n−1)b^{n−2}(∂_ib)G, and two edge
mixed contributions sum b^{n−1}∂_iG. This proves (9) A,B.

**Correction to prose for C_n**: it is not generally true that each
term vanishes just because it has three first ghost derivatives:
the mixed graph has a second derivative. Internal bb edges
do vanish individually (c_i G=0). At two b−ghost boundaries, after
cyclic Koszul sign, the remaining term is
  ½ b^{n−1} [ (∂_1 G)c_2 − (∂_2 G)c_1 ]
 = ½ b^{n−1} c_1 c_2(−∂_1 c_2 + ∂_2 c_1)=0.
The equality uses Grassmann ordering and ∂_1c_2=∂_2c_1, i.e.
the stated symmetrized relative ghost differential/EOM.
C_0 has no b and Q1 zero. This pays the proposition as written
with a one-line proof repair, consistent with exact finite checker.

The resulting derivative Koszul complex over C[p_1,p_2]
on each n tower A_n→B_{n−1,1},B_{n−1,2}→C_{n−2} has
maps proportional to (p_2,−p_1), then (p_1,p_2);
all constants nonzero. Kernel at middle equals image
by coprimality, first arrow injective, last quotient constants.
Formal E2 has only ghost number2, so all higher differentials
vanish by ghost grading, independent of any fixed-representative
claim about C_n. Positive-loop charge on undressed C_n itself
can be nonzero at higher order, requiring completion; the
cohomology claim concerns classes/survivors. The filtration
per finite bidegree is finite, so collapse of spectral sequence
pays count in perturbative formal setting. No comparison to
finite-N multi-trace, nonperturbative vestiges or physical ring.

At finite checked bidegrees modular rank gives rational lower
bound only; exact formal nilpotence and C tower surviving
above provide matching upper rank on diagonal, others saturated.
This supplements the all-N analytic planar proposition,
not an independent proof of all-N local physical generator
normalizations or high-loop raw lattice action. No new score.
