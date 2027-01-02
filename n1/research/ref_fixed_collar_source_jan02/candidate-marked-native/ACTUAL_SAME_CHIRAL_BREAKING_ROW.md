# Exact literal same-chirality breaking row, including auxiliary Schwinger-Dyson

Scope: original Paper finite lattice, pinned 986dd35e0c0c930b90b0cd5886fb066ff7126be0, smooth literal observables, actual Weight regular support and index in 4Z as in Step11. This is not the full physical subspace or selected external current normalization. It proves an exact zero away from finitely many contact sites for one concrete breaking row and determines those contacts without an inverse Pfaffian. On the genuine initial schedule it also supplies a global averaged gauge-only bound on those strength-strength coefficients. All prior native/source restoration and deep-scale limits remain separate.

## 1. Actual auxiliary Schwinger-Dyson identity

Use the W and star product from ACTUAL_MIXED_AUXILIARY_CONTACTS. The original raw right Berezin integration by parts gives, for arbitrary raw O and any fixed U,
```
berezin(gaussian(H) (d_i O + O slopeForm(H)_i)) = 0.
```
This is the pointwise identity used in Paper.Supervariation.gluino_identity, by Paper.Vary.deriv_gaussian and the original right derivation. On the regular germ H=C0 D is skew, slopeForm(H)_i=sum_p H_pi lambda_p. The star receiver with O=W(S) gives exactly
```
fiber_U( S slopeForm_sigma(H)_i + sum_j (1-D)_ji d_j S ) = 0
```
because sum_p kappa_jp H_pi = (kappa H)_ji = (-C0)(C0 D)_ji = D_ji. The transposed column ji, rather than ij, follows directly from the right derivative. Equivalently fiber(S star slopeForm_sigma(H)_i)=-fiber(d_i S). The general raw identity needs no skew assumption, and the displayed simplification uses the literal skewness on the admitted regular germ. This identity is unnormalized and holds also at zero modes. With original scalar gluinoShift at x, the entire integrated raw shift part of the response equals the corresponding variation shift pointwise in U. In particular if the external physical O has no lambda support at x, this entire shift response is zero pointwise, even though the overlap row is nonlocal and individual auxiliary cross contractions need not vanish. This is stronger than a bound on separated individual terms; it does not identify the other gauge-force response with the physical current.

The original pair rotation in Paper.Block gives continuous, not merely quarter, selection: for an auxiliary ordered word of charge q, fiber(S) vanishes at a regular gauge field unless q=latticeIndex, since for every real angle the phase of S is exp(i angle q), and that of the fiber is exp(i angle index). This includes arbitrary gauge-only coefficients. In particular vacuum and charge-zero terms live only on index zero, and a charge +4/-4 auxiliary word can live only on that respective index sector. The original index in 4Z gives the same-chirality pair rule but is not a proof that all index sectors vanish.

On an actual strict admitted interval in a gauge direction the index is constant: regular overlap sign is continuous there, latticeIndex continuous and integer-valued by Paper.Index.index_rank. Differentiating the finite Grassmann polynomial fiber at fixed angle thus commutes with its charge projection; no forbidden charge derivative survives. In more explicit source notation Q_l=W^-1(form(C0 D'_l)), we have for a differentiable S(U)
```
D_l fiber_U(S(U)) = fiber_U(D_l S) + fiber_U(S star Q_l).
```
The auxiliary c_aux is constant and the quadratic raw Gaussian is central, so this follows by differentiating the finite raw exponential. On each forbidden-charge S both the left side and first term vanish; the full starred score contributes zero, not necessarily each of its degree/charge terms. This is a pointwise strict-germ formula, not permission to discard cutoff derivative/boundary or to claim the current divergence.

## 2. Exact literal one-strength test

Use original ordered external O_y=F_{rs}(y).lambda_s(y), with r<s a fixed face p=(r,s) (to avoid confusion, denote its spin index b below), and output supervariation spin index alpha. Assume chirality b = -chirality alpha. This is the same chirality as every nonzero letter of the original Step24 current J^mu_alpha and turnField_alpha. Use the same original normalized massless literal expectation; all displayed identities also hold unnormalized with vacuum numerator weights. Write
```
A_p(y) = E_vac[a0_p(y)],
G_p,ij(y) = E_vac[ sum_a F_p^a(y) F_ij^a(y) ].
```
These are actual *gauge-only* expectations with the literal nonnegative massless Pfaffian and fixed w, not a free or Gaussian approximation. G_p,ij is antisymmetric in ij; repeated directions give zero. At all distinct sites the same-chirality raw ordered pair integral is identically zero, while at the same site its exact contact is C_bt delta_color, multiplying the local vacuum numerator. This comes from W^-1(lambda_b lambda_t)=sigma_b sigma_t-kappa_bt and index in 4Z. In particular
```
E[O_y J^mu_alpha(z)]
 = -delta_(y,z) sum_ij G_p,ij(y) (gamma_i gamma_j gamma_mu C)_alpha,b.
```
Here the sign is because original order is lambda_b then lambda_t, hence C_bt=-C_tb. The current is exactly the forward strength in Paper.Step24, not a clover or exchanged-gamma current. There is no distance-decay approximation.

Similarly, the shift of O_y at x is zero for this chirality: two gammas times C preserve chirality, so its alpha,b entry vanishes. The original ordered Pauli derivative in ACTUAL_STRENGTH_CONTACT_CHANNELS has equal-sign epsilon terms with distinct colors; their same-chirality vacuum pair vanishes exactly. The delta-color term has sum_a=3, so at x=y:
```
E[variation_x,alpha O_y]
 = -3 delta_(x,y) A_p(y) ((gamma_r-gamma_s) C)_alpha,b .
```
At x not y this follows directly also from Step24.variation_far. No external scalar insertion is implicitly appended to this variance result; a gauge-only multiplier independent of the turned link is allowed, but a general mixed test has additional variation terms.

Combining the exact Paper.Supervariation.variation_identity with the literal Step24.breaking definition (response MINUS beta/4 backward current difference), the complete finite result is
```
E[O_y breaking_x,alpha]
 = -3 delta_(x,y) A_p(y) ((gamma_r-gamma_s) C)_alpha,b
   + (beta/4) sum_mu (delta_(x,y)-delta_(x-e_mu,y))
           sum_ij G_p,ij(y) (gamma_i gamma_j gamma_mu C)_alpha,b.
```
In particular the full integrated breaking row is **exactly zero** outside x=y or x-e_mu=y, even at arbitrary beta. This includes the raw nonlocal response and its cubic/linear terms combined. At a predecessor the second Kronecker delta has the opposite sign to the onsite delta when written with the positive gamma expression; equivalently the breaking contains +beta/4 times the original ordered predecessor current. The exact predecessor coefficient is not inferred from a0 or guessed equipartition. Onsite and predecessor can coincide only in degenerate mesh cases, and the Kronecker expression handles them without division. For the actual even N>=2 periods they are distinct from x.

For a smooth test h(x) in an interior chart, sum over x with h(x) (use exactly the same lattice derivative convention, AP seam smearing separately where needed):
```
sum_x h(x) E[O_y breaking_x,alpha]
 = -3 h(y) A_p(y) ((gamma_r-gamma_s) C)_alpha,b
   + (beta/4) sum_mu (h(y)-h(y+e_mu))
            sum_ij G_p,ij(y) (gamma_i gamma_j gamma_mu C)_alpha,b.
```
Thus the divergence contact is a discrete derivative test, not the onsite constant. The actual physical row may include powers of spacing, external Z, current mixing and normalization, which must multiply this formula in their original slots; it is not the assertion that it tends to zero. For a physical current with mixed chiralities the other charge components must be included. Arbitrary mixed S is still governed by the full star receiver and need not have this zero.

## 3. Actual initial gauge-only bound for the derivative contact

Here use the same literal positivity and denominator lower proof from ACTUAL_CENTERED_VACUUM_CONTACT, not native Gall nor any mass gap. On the initial even-period AdmittedSeries, define energy E(U)=sum_{fine p} (1-a0_p) = sum chord_p^2/2. With the original scaled density G product c exp(-beta E), G<=1 and cutoffs <=c_max, that proof gives normalized
```
P(beta E >= v) <= min(1, exp(K N^4 (log beta+log N+1)-v)).
```
The denominator lower uses the genuine AP free singular value, Haar small-ball and beta/N^2 -> infinity as spelled out there; K is fixed for the original cutoff. Integrating this tail gives
```
beta E_vac[E] <= K N^4(log beta+log N+1)+1.
```
For every actual p,q based at y, |F_p . F_q|<= (|F_p|^2+|F_q|^2)/2 <= (1-a0_p)+(1-a0_q), since SU2 has |F|^2=1-a0^2. All forward faces at the distinct fermion roots are genuine fine faces. Sum over y, fixed p and ordered ij (finite repetitions), to get
```
(1/N^4) sum_y sum_ij beta |G_p,ij(y)| <= C(log beta+log N+1).
```
This spatial average avoids asserting any special seam translation covariance. For bounded smooth external h with local spacing a and |h(y)-h(y+e_mu)|<=C_h a on its supported chart, the derivative contact averaged against any bounded test at y is O(a (log beta+log N+1)) in the displayed bare coefficient convention. It does not include physical field renormalizations or all-depth accumulation. The actual initial condition log beta<=N alone is not enough to infer a log beta ->0, so no vanishing claim is made from this bound. The first onsite scalar coefficient has A_p(y)->1 uniformly from the initial same-literal concentration; it is a distinct finite contact and cannot be canceled by ignoring the derivative term or multiplying away physical normalization. Exact coefficients and their required selected normalization remain part of the hfin/hb and mixed physical matching problem.
