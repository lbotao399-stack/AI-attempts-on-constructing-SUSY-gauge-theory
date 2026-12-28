# A physical positive channel, exact cancellations, and a conditional sign margin

Author: OpenAI ChatGPT, GPT-6 Astra Pro, distinct route agent
/root/fu01_signed_route, under Guo Shaoyang. FU01 continuation of PR #261,
locked input 426a847ae2adc11a07d7c83394b946b4ebd47243.
This note supplies an exact original-measure channel decomposition and a
conditional quantitative endpoint theorem. It does not claim that the
remaining physical polarization hypothesis has been proved.

## 1. Same physical witness and projected definitions

Keep the original normalized Wilson–Majorana thermal law, full compact
SU(2) links, oriented Pf(CD)/Pf(C), full four-component spinor, both source
orders, every momentum, both thermal arcs, beta=4 log N, m=1/2592,
3|N, N>=36, and t=N/3. Products below are products of two independently
integrated original histories. No common fixed exterior is substituted.

Use the original reflected 2-by-2 source Gram matrix G_sigma(t) for the
electric and magnetic source rows, in both original temporal spin
projections sigma=+,-. Its definition and spin labeling are pinned in
PR #207, commit 2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6,
n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md,
first paragraph and section “Passing the band to the physical measure”.
The positive-mass application and frequency theorem are at the same commit,
reviews/positive_endpoint_frequency.md, equations (1)–(2), already copied
into the locked #261 packet. These are inherited analytic inputs. The
matrices are positive semidefinite. Whenever inverses or ratios are used
below, require G_sigma>0 as an explicit finite-N premise. The inherited
theorem guarantees this eventually, with no numerical onset supplied.

Write e=(1,0)^T and w=(1,1)^T. Set

a_sigma=w* G_sigma w=(c2+sigma c1)/2,
q_sigma=Re(e* G_sigma w),
L_sigma=-partial_0^c G_sigma,
u_sigma=w* L_sigma w=-partial_0^c a_sigma,
v_sigma=Re(e* L_sigma w)=-partial_0^c q_sigma.                 (1)

The real part is taken after the full original contraction. Neither
spin projection is deleted: the physical formulas below recombine both.
All source factors and normalizers remain inside G_sigma before integration.

Let k_i be the original ell_i readout of chi^E with full chi probe.
The inherited reflected mixed-source representation gives
q_+=(k2+k1)/2, q_-=(k2-k1)/2. The exact source identities are

T0=gamma0 chi^E,  S0=gamma0 chi-2 T0.

Because ell1(gamma0 H)=ell2(H) and ell2(gamma0 H)=ell1(H),
tau1=partial k2=-(v_++v_-),
tau2=partial k1=-(v_+-v_-),
s1=partial c2-2 tau1, s2=partial c1-2 tau2.
Thus the original source identities, before any approximation, give

p=P/Z^2 = 2(u_+ v_- - u_- v_+),
delta=hat_delta/Z^2 = 2(a_+ v_- + a_- v_+).                  (2)

This also fixes the derivative and spin-label signs.

## 2. An exact original-measure cancellation

In the expansion of p, every same-spin product cancels:
u_+v_+ and u_-v_- have identically zero coefficients. This cancellation
holds after the complete original integration at every admitted finite N,
not on a flat field or a finite surrogate. At the source level the
electric self-channel likewise cancels because S0=gamma0(chi^B-chi^E)
and T0=gamma0 chi^E.

Consequently a proof retaining only one positive temporal-spin Gram
channel cannot produce a strict sign of the physical numerator: that
channel's same-spin contribution to p is exactly zero. The surviving
opposite-spin products in (2) are indispensable. Positivity of G_sigma
does not imply 0<=q_sigma/a_sigma<=1.

## 3. A positive channel that really survives

Put s=sinh(log(2593/2592))=5185/(2*2592*2593). Define the actual
physical frequency defect

eta=max_sigma ||G_sigma^(-1/2)(L_sigma-s G_sigma)
                          G_sigma^(-1/2)||.                 (3)

Definition (3) and the conditional theorem require G_sigma>0 at the
particular N. No pseudoinverse extension at a singular matrix is claimed.
The positive-mass frequency theorem proves strict positivity eventually
and eta -> 0, but gives no numerical onset.

Write the undifferentiated physical Gram matrix as

G_sigma = [[A_sigma, X_sigma],[conj(X_sigma), B_sigma]],
C_sigma=Re X_sigma.

These C_sigma are mixed scalar entries, not charge conjugation.
A_sigma and B_sigma are nonnegative complete electric and magnetic
thermal norms, strictly positive under the stated finite G_sigma>0
premise; |C_sigma|<=sqrt(A_sigma B_sigma). Then

a_sigma=A_sigma+2 C_sigma+B_sigma,
q_sigma=A_sigma+C_sigma.

The frequency-centered numerator is p0=2 s^2 D0, where the exact identity is

D0=a_+ q_- - a_- q_+
  = B_+ A_- - B_- A_+
    + C_+(A_- - B_-)+C_-(B_+ - A_+).                       (4)

The first term 2 s^2 B_+ A_- is a genuinely positive channel consisting
of two separately integrated physical diagonal norms. The second term
and both mixed terms remain. No reference-product measure enters (4).

For fixed actual A_sigma,B_sigma, the sharp Cauchy enclosure is

D0 in [B_+ A_- - B_- A_+ - R_C,
       B_+ A_- - B_- A_+ + R_C],
R_C=|A_- - B_-| sqrt(A_+ B_+)
    +|B_+ - A_+| sqrt(A_- B_-).                            (5)

“Sharp” means sharp over mixed entries allowed by these two Gram
constraints, not that equality cases occur in the original gauge theory.
When sqrt(A_-)>sqrt(B_-) and sqrt(B_+)>sqrt(A_+), the lower endpoint
factors exactly as

D0 >= (sqrt(B_+)-sqrt(A_+))(sqrt(A_-)-sqrt(B_-))
       (sqrt(B_+ A_-)-sqrt(A_+ B_-)) >0.                    (6)

Thus opposite positive-channel norm dominance would control all mixed
terms structurally. It is a measurable condition on four full physical
norms, not a pointwise clover bound or positivity of a bare mass.

## 4. An explicit physical hypothesis and complete finite margin

For real constants R>1 and 0<=r<1, suppose the actual same-N matrices obey

A_- >= R^2 B_-,       A_+ <= r^2 B_+.                       (Hpol)

No assertion of Hpol for the original interacting measure is made here.
Set alpha_sigma=q_sigma/a_sigma. Direct optimization of
(A+C)/(A+2C+B), keeping |C|<=sqrt(AB), gives

R/(R+1) <= alpha_- <= R/(R-1),
-r/(1-r) <= alpha_+ <= r/(1+r),

sqrt(A_-/a_-) <= R/(R-1),
sqrt(A_+/a_+) <= r/(1-r).                                  (7)

Negative alpha_+ and alpha_->1 are expressly allowed.

Define
J=R/(1+R)-r/(1+r),
D=R/(1+R)-r/(1-r),
K=R/(R-1)+r/(1-r).
Let eta<=h s with h>=0, and set

C_P=J-(2h+h^2)K,       C_D=D-hK.                           (8)

The frequency form bound (3) yields

|u_sigma-s a_sigma|<=eta a_sigma,
|v_sigma-s q_sigma|<=eta sqrt(A_sigma a_sigma).

Using (2), expanding both independent products, and retaining the
quadratic defect term therefore proves

p >= L_P=2 s^2 a_+ a_- C_P,
delta >= L_D=2 s a_+ a_- C_D.                              (9)

Indeed the numerator defect has magnitude at most
2 a_+ a_- (2s eta+eta^2)K; the determinant defect is at most
2 a_+ a_- eta K. These are frequency/source errors in the complete
physical amplitudes. They do not alter or tighten #261's sewing error.

A completely rational sufficient parameter choice is

R=2, r=1/4, h=1/20:
C_P=91/400, C_D=13/60,

p >= (91/200)s^2 a_+a_-,
delta >= (13/30)s a_+a_-.                                 (10)

These coefficients are conditional bounds, not evaluated physical margins.

## 5. Exact comparison with locked #261

Keep precisely the already proved, unchanged #261 quantities

|p-p*|<=E_P=4608 sqrt(2) N^3(2 kappa e+e^2),
|delta-delta*|<=E_D=9216 N^3(2 kappa e+e^2).

Equation (9) implies the rigorous signed intervals

p* >= L_P-E_P,        delta* >= L_D-E_D.                   (11)

Hence L_P>2E_P certifies p*>E_P, while L_D>2E_D certifies
delta*>E_D at the same N and same physical mass. The factor two
is required when demanding that the retained anchor itself dominate
its full sewing error. No vacuum-ratio lower bound is added.

For the choice (10), the exact finite comparison is

(91/200)s^2 a_+a_->2E_P,
(13/30)s a_+a_->2E_D.                                    (12)

No N is declared to satisfy (Hpol), eta<=s/20, or (12) in this note.
The certified domain is exactly the admitted N for which these original
physical quantities have separately certified bounds.

Conditionally, if Hpol with fixed R=2,r=1/4 holds eventually, the
inherited eta->0 gives eta<=s/20 eventually. Both original a_sigma have
rate -log(2593/2592)/3, so a_+a_- has the same exponential rate as c2^2.
Locked #261's E_P+E_D has strictly smaller rate. Consequently (12)
would hold eventually. This conditional statement has no numerical
onset; N=600006 is not assigned to it.

## 6. What failed and the minimum remaining physical supply

The individual positive spin channels cancel exactly from the original
numerator. Expanding both spin projections reveals the surviving positive
B_+A_- channel but also the two mixed terms (4). All of them are real
physical integrals under one law. The positive-mass frequency theorem
controls L_sigma relative to G_sigma; it does not control the electric
versus magnetic orientation within G_sigma. Its equal exponential rates
in all source directions do not imply Hpol.

The new missing physical input for theorem (10) is therefore the two
norm inequalities A_- >=4B_- and 16A_+<=B_+ on the original integrated
projected Gram matrices, with an explicit N window if a finite certificate
is desired. The exact optimized interval (5) allows weaker data when
available. This identifies a concrete positive-integral target while
retaining every mixed contribution. It is not a proof of an endpoint,
a determinant margin, a regular root, or a two-endpoint bracket.

verify_signed_projected_channel.py checks the original full 4-spinor
readout interchange, polynomial cancellations and sign conventions,
the optimized mixed-term factorization, and exact rational conditional
margin arithmetic. Its finite inputs are algebra tests only. It evaluates
zero interacting gauge integrals and does not check Hpol.
