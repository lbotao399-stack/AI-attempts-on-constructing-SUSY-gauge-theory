# C15 W5: actual outer fine-law difference test, first-shell gate

Native pin 3456e5e75cf8d4cd558955a5c7638fba2d68f464:
YM/RG/Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad
32–51, 53–79, 123–133. W5 normalized_conditional_gauge_derivatives.md
b87daed94a7e569aea587fe8b4033055e2efeb62 17–25, 73–85 fixes the
outer density H(U)=K(U,V) rho_k(U) f_k(U), with positive integrable body
as a hypothesis. W5 open_covariance_supplier.md
d22e3ef62262c49bdce75d7f5fe1a6a9ae8e43f7 431–457 covers the first
lifted Pf response and compact-cell supports, 518–523 names the unpaid
normalized conditional law. No incoming-law substitution is made.

**Target certificate.** For each pair of fine links i,j, fix the entire
other background. Independently choose old/new values at i and j, giving
H_ab, a,b in {0,1}, and bound the supremum of
D_ij = |log(H_11 H_00 / (H_10 H_01))|.
If the fine prior is product Haar with a common conditional support and
the relevant densities strictly positive, this bounds the log-density
oscillation for varying j in the conditional at i, hence
c_ij <= tanh(D_ij/4). Uniform weighted row condition
Q_b := sup_i sum_{j!=i} exp(b dist(i,j)) tanh(D_ij/4) < 1
is a sufficient first-contact outer covariance gate. Products of the
influence matrix have weighted row sums <= Q_b^k by the triangle
inequality; comparison on a pinned observation region and geometric
summation give exp(-b d)/(1-Q_b) times support oscillations. One still
needs actual quasi-local oscillations of the observed conditional means
(for example a proved approximation by functions of a fine region),
ordered multi-contact rooted estimates, and W5's actual smallness
margin. A signed branch or a constrained/nonproduct support needs its
own comparison, not these formulas at zeros.

**Which ancestors can contribute directly.** Fix V. After summing bond
labels, a site factor at x reads only the literal frame path and branch
comparisons of expandAt(embed x); an edge factor reads its endpoint
frame paths and its translated length-L connector paths. Count *all*
branches that can be consulted, not just the current winner. A changed
fine link can directly change only the ancestor factors whose path
supports contain it. If the ancestor factor index sets for i,j are
disjoint, none has a direct mixed response, but log K generally does.
On common-support positive factors, let P00 be the exact conditional
frame posterior, Ri and Rj the products of changed factor ratios.
Then, without linearization,
  K11 K00 /(K10 K01)
    = E00[Ri Rj] / (E00[Ri] E00[Rj])
    = 1 + Cov00(Ri,Rj)/(E00[Ri] E00[Rj]).
Thus the missing log K term is either a common ancestor or propagation
between its frame supports. Positivity of the *summed* K is not
common-support positivity of individual frame factors: a strict
frame selector can change support, and this likelihood-ratio proof
then is not licensed. A robust implementation can instead sum the
union of changed frames first, conditional on its unchanged boundary,
before taking ratios (the local partition for each boundary is
positive when unchanged boundary values are feasible and some local
frame assignments remain feasible). The numerical bounds must be
proved for the resulting boundary functions, not copied from Ri.

**Wilson and first Pf pieces.** In the bare plaquette body,
D_ij^W <= 4 beta_W times the number of common plaquettes, since the
normalized SU(2) trace is in [-1,1]. For a nondegenerate 4D lattice
each fine link meets six elementary plaquettes, with 18 distinct
other links in this stencil. The conventional unsigned Wilson
budget 18 tanh(beta_W) < 1 already needs
beta_W < atanh(1/18) < 1/17 before any additional expense. This
is failure of this sufficient termwise budget at weak coupling;
it is not non-mixing evidence for the original outer law. The
four-corner 4 beta_W bound for a single plaquette is exact:
choose the varied links in {I,-I}, other two I, so the normalized
loop is (-1)^(a+b). This fixture pays only that one common plaquette.

For the actual first lifted Pf factor on a positive fixed-sign
interpolation D(s,t)=L_op(U_i(s),U_j(t)), define E_i,E_j using the
source's full cell supports. If those are disjoint and the word
supports of D's entries contain no common i,j dependency, then
D_st=0 (in general retain it). Exact differentiation gives
  (log Pf)_st = (1/2)Tr(D^-1 D_st - D^-1 D_t D^-1 D_s).
With uniform oriented nonzero Pf, and both off-diagonal resolvent
norms <= (2/gamma) exp(-alpha dist(E_i,E_j)), the second term has bound
  (2 rank(1_Ei)/gamma^2) ||D_s|| ||D_t|| exp(-2 alpha d)
(or take the smaller support rank). Cyclic trace restricts to E_i,
and both resolvents must bridge between E_i and E_j. Integrate along
the two actual link paths to obtain the finite D_ij^Pf. Uniform gap
must hold on that whole rectangle, not merely at corners. This uses
the original first lift and supplies no later interacting-body estimate.
The body/contact at overlapping cell supports stays local but has to
be paid, not discarded.

**Shortest useful export.** For each admitted history and actual V
pin: stage, protocol and exact H; minimum nonzero body/support regime
or an approved conditional law on its constrained support; ancestor
factor-to-link chart including all branch tests; and outward row budgets
for the exact *combined* four-corner logs (or a weaker block/constrained
comparison with proved bounds). Separate Wilson, Pf, K and remaining
effective body envelopes unless correlated cancellation is proved on
the same four configurations. The Wilson diagnostic shows why an
unsigned linkwise budget is not a useful large-beta route on its own:
one should pursue same-body comparison on blocks/conditioned charts,
or a direct covariance certificate for the actual marks. No sampled,
external, or nonnative measure certifies this test.

