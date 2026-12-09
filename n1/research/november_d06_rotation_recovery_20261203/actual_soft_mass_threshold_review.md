# Independent scope and calculation review: Wilson mass threshold and pivot contact

D06 Issue #300 / PR #303. Operator Renko6626; distinct native OpenAI
Astra reviewer r91_referee, not a human referee. No Codex. Input
c62eaefc7b5c569e7d430226c979055c369d3400. The scientific decisions
below apply to the named proof bytes, not to the future head of the PR.

**PASS (bounded actual-source flat-jet claim):**
actual_soft_mass_threshold.md, SHA256
ac57f65eba7ffaf92171cd4fe56771e5d35e8045e780e394b3ed91bcd0c90aec.
Checked the R78 generator and compatibility constraints (blob
69cec95f49d52927e6a12e564e7cd27e2de68d43), R90 source normalization,
Ward jet and local curvature conventions (820096e05e7f4f20cba46107a693140e44e1b0e2),
and the strict-subpole owner input (f2f17d338387bba7ef075c905fcffe116fae9151).
In particular the following checks are substantive and do not assume the
target rotation invariance:

* Differentiating the paired forward/backward Wilson hops in the midpoint
  convention gives the one-link momentum shift by half the external momentum
  and the zero-total-momentum seagull. The +k vertex connects l to l+k.
  The real signed Pfaffian is nonsingular locally; for log modulus the
  Majorana factor relative to trace log D is exactly 1/2. The adjoint
  charges of fundamental i sigma3/2 sum in squares to two, not three or
  one. Translation at opposite momenta converts the uniform additive mass
  derivative per volume into precisely the site derivative Hessian.
* On the flat AP mesh the scalar denominator equals
  m²+2(1+m)sum w+2 sum_{i<j} w_i w_j. The compressed and exact functions
  are uniformly close on a real parameter cube, not merely at a point:
  perturbing both mass and a bounded link profile costs O(c|m|) in operator
  norm. A fourth-derivative polynomial bound plus third mixed real differences
  transfers this function error. The AP alias bound uses a smooth periodic
  integrand and loses only arbitrary fixed powers of beta. Finite differences
  on integer external rays recover each fixed Taylor coefficient while
  paying those losses with higher interpolation order. No derivative of a
  discrete momentum and no limit of an interacting signed ensemble is used.
* Near the sole Wilson pole, D-D_c=O(|l|²) and V-V_c=O(|l|) recover one
  full infrared power in the mass derivative of each fixed momentum
  Taylor coefficient. Integrating rho^(-2-n) gives the logarithm at n=2
  and O(|m|^(2-n)) for n>=4. The other corners are regular. This
  bound does not control the coefficients uniformly as n tends to infinity.
* Independently expanded the two-vertex Euclidean Clifford trace. After
  the Feynman shift, the scalar term's integrated mass derivative is
  independent of Delta by the four-dimensional radial integral and thus
  cancels exactly at zero external momentum. Moving the integration cutoff
  creates no finite surface term after the mass derivative (shift cost
  O(1/L)). The transverse part has sign plus for mass derivative of
  **log Pf** at positive mass, sign minus at negative mass; this is not
  the effective action with opposite sign. The resulting j-th beta
  integral is (j!)²/(2j+1)!. The independent transverse divergence
  calculation has sphere factor 1/(8pi²), average -8/3. Both calculations
  yield H22/p² = 1/(6pi²m)+O(log(1/|m|)); the action mixing in
  component conventions is half this. The fourth-degree leading
  coefficient is -T_R/(60pi²m³). The stated negative-strip integral uses
  log(b1/b2), not log(b2/b1).
* Scope: this computes the opposite-soft flat Hessian of the actual
  Wilson observable at the named bare mass. It is neither the general
  off-shell two-independent-momentum tensor at fourth or higher order nor an
  assessment of rough gauge histories, source-weighted thermal gaps,
  mass tuning or the D10 limit. The D06 physical covariance gap is unchanged.

**PASS (separate local part of same-law gauge covariance):**
actual_pivot_contact_split.md, SHA256
305a778f76dc10e89cb3e5efccd59b9c1d994dde240627686d097aacedee3319.
For fixed sparse mask the actual R78 action and each truncated local
mark see at most one pivot per term, giving the product conditionals
and the PSD law-of-total-covariance decomposition. The R90 positive-cosine
local chart/single-link lower bound survives averaging over masks: retain
the identity orientation, sum the positive contributions of those pivots
whose translations put them in the interior of the positive-cosine slab,
and pay the independent temporal dilution |J|/N. No simultaneous good
exterior or lower bound for arbitrary masks is needed. This witnesses
an inverse-polylog piece of the scalar history variance, strictly less
information than locating its whole spectral measure. Time-slice
locality makes its C'C' kernel exactly diagonal. Mixed readings are
reflection-even after symmetrization, hence are even clock polynomials
of the stated degree. Bernstein on the dense grid and Markov on [0,4]
give the a² R⁴ price of the twice-subtracted physical reader; its
scalar-scalar contact is constant so gives zero exactly.

The additional four-dimensional estimate is specifically for the
q-q part: symmetrize masks, not the noncovariant spatial definition of g.
For the unnormalized torus DFT, positive domination by the true q symbol
gives sum |kernel|² <= sup(symbol)², with no volume loss. The support
contains O((1+R)^4) sites. Cauchy gives the factor (1+R)^2; the
vanishing smooth test jets give (aR)^4 before the a^-2 engineering
price. These produce the asserted O(a²(1+R)^6 M_m). No corresponding
genuine lower weight for this q kernel was derived; no assertion that
the complete physical mass or canonical traceless insertion equals a
difference of these gauge probes. Conditional covariance positivity is
exact in the compressed law, not automatically in the signed law;
the pinned bounded-probe transfer permits the stated superpolynomial
comparison, not a new signed-law conditional factorization.

**Independent finite replay.** Alongside the analytic review, independently
ran Lean 4.36 through the existing audit project's lake environment with
`lean -t0 -DwarningAsError=true SoftThresholdAlgebra.lean`
(file SHA256 646352cbc379fa34b449ffb541bafc82864931e1f1d9cb8f37f016ea5825e3af).
Exit 0, 17 printed theorem axiom lists, all limited to propext,
Classical.choice and Quot.sound; no sorryAx. Ran
`python3 -I -B verify_soft_threshold.py`
(SHA256 53fb585f1b642d28f49ee51825a737744a10e09d8c95bf19261c81bc35121223).
Exit 0, 1,331 exact finite checks. These cover the finite algebra and
selected probes; neither test is a Lean formalization of the analytic
infrared estimates, the signed transfer or D06.
