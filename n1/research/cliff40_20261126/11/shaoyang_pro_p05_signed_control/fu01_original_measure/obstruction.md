# Actual reference-density oscillation after center conditioning

Human operator: Guo Shaoyang. Author: ChatGPT GPT-6 Astra Pro,
agent /root/fu01_obstruction. Bounded FU01 contribution to PR256.
Input head: 84406798eefa2d598621201d330361614a3e9d10.
The signed-law interface is PR260 at
cdb55837522bedf2bc352cfccf98e98823350bd8, PROOF.md section 3;
PR246 is e5bb30e5900fd62b7ee42264d974b0359404d75d.

## 1. Exact original-law normalization

Take the original periodic compact SU(2) gauge links on an N^4 torus,
N>=3, temporal antiperiodic Majorana seam, V=N^4, and
S(U)=sum_p(1-Tr(U_p)/2), with 6V plaquettes. The target coupling is
beta=4 log N. Every statement below holds at each original negative mass
m=-t in the common admitted interval
0<t<=min(1/2592,3/(25 log N)); it does not locate a physical tuned root.

Choose a fixed strictly positive, continuous, center-invariant comparator
p_c(U). The reviewed P05 ramp comparator is an example at every such t.
It uses the inherited oriented normalization Pf(CD)/Pf(C). Write
$$
d\nu_0={p_c(U)dU\over Z_{c,0}},\qquad
C_\beta=E_{\nu_0}e^{-\beta S},\qquad
w_\beta={e^{-\beta S}\over C_\beta}.
$$
Thus E_{\nu_0}w_beta=1 exactly. Neither C_beta nor a fermionic partition
is silently set to one. With
P=p/p_c and M=M_r/p_c, including every original canonical source degree,
$$
E_{\nu_0}(w_\beta P)={Z_\beta\over Z_{c,\beta}},\qquad
{E_{\nu_0}(w_\beta M)\over E_{\nu_0}(w_\beta P)}
={\int e^{-\beta S}M_r\,dU\over Z_\beta}.                 \tag{1}
$$
These are the original interacting physical integrals. The beta=0 law is
only an auxiliary positive reference. Compactness permits the beta down
to zero limit of the inherited finite positive-transfer bounds.

The action bound 0<=S<=12V supplies the actual normalized interval
$$
{e^{-12\beta V}\over C_\beta}\le w_\beta\le{1\over C_\beta},
\qquad e^{-12\beta V}\le C_\beta\le1.                    \tag{2}
$$
For example e^{-12 beta V} and e^{12 beta V} are explicit valid endpoints
when C_beta itself has not been estimated. They are not volume-uniform.

## 2. New exact lower bound on the required density range

For every even N, define a periodic center field
$$
z_\mu(x)=(-1)^{\sum_{\nu<\mu}x_\nu}.
$$
Every fundamental plaquette of z is -I. Its adjoint links are all I.
Hence the original Dirac matrix, physical Pfaffian, and every canonical
source minor are exactly the same at U=I and U=z, including the thermal
seam. Their gauge actions are respectively 0 and 12V. The comparator is
also unchanged. Consequently
$$
{w_\beta(I)\over w_\beta(z)}=e^{12\beta V}.               \tag{3}
$$
The comparator law has full support and the density is continuous.
Neighborhoods of both fields have positive reference measure. Therefore
every almost-everywhere interval a<=w_beta<=b must obey
$$
b/a\ge e^{12\beta V}=N^{48V}\quad(\beta=4\log N).         \tag{4}
$$
This is a lower bound on the *essential density range*, not an assertion
that either individual field has positive Haar mass. Normalization
cancels in the ratio. It cannot be repaired by renormalizing the same w.

The large oscillation in (3) leaves P and canonical M unchanged. It is
therefore useful to integrate center variables exactly before applying
a likelihood-box argument. That disintegration itself is inherited:
see the archived c14_adjoint_conditional_sign_obstruction.md. We do not
claim it as a new sign-cancellation theorem.

## 3. Center integration still leaves an extensive essential range

Let A_b=Ad(U_b), select measurable lifts R_b(A), and write
U_b=sigma_b R_b(A), sigma_b in {+1,-1}. Haar and the center-invariant
comparator give independent uniform sigma conditional on A. Set
$$
\tau_p(A)=\tfrac12\operatorname{Tr}R_p(A),\qquad
Q_\beta(A)=2^{-4V}\sum_\sigma
 \exp\!\left(\beta\sum_p\tau_p(A)(d\sigma)_p\right).
$$
Changing lifts just relabels sigma. If bar_nu_0 is the pushforward of
nu_0, exact conditional expectation gives
$$
\bar w_\beta(A)=E_{\nu_0}(w_\beta\mid A)
 ={Q_\beta(A)\over E_{\bar\nu_0}Q_\beta},\qquad
E_{\bar\nu_0}\bar w_\beta=1.                             \tag{5}
$$
The constant e^{-6 beta V} cancels *between* the two displayed normalizers.

Jensen and the inherited read-six center bound give, for every A,
$$
1\le Q_\beta(A)\le H_\beta:=\cosh(6\beta)^V .
$$
Thus H_beta^{-1}<=bar_w_beta<=H_beta is an explicit certified interval.
At beta=4 log N,
H_beta=[(N^48+1)/(2N^24)]^V. This is a genuine original-law bound,
valid for frustrated adjoint backgrounds too; no ferromagnetism of a
general center conditional law has been assumed.

Here is a new obstruction even after that complete conditioning.
Compare the flat quotient A_flat with the actual constant-link field
$$
R_1=i\sigma_1,\qquad
R_2=R_3=R_4=(I+i\sigma_2)/\sqrt2.                         \tag{6}
$$
All six commutator traces are exact: tau_(1,j)=0 for j=2,3,4, while
tau_(i,j)=1 for 2<=i<j<=4. Thus three whole orientations, 3V plaquettes,
have zero center coupling, and the other three have coupling beta.

For completeness the elementary character expansion for any nonnegative
plaquette couplings J_p is
$$
2^{-4V}\sum_\sigma e^{\sum_pJ_p(d\sigma)_p}
=\prod_p\cosh J_p
 \sum_{\mathcal F:\,\partial\mathcal F=0}
       \prod_{p\in\mathcal F}\tanh J_p .                 \tag{7}
$$
The boundary is taken modulo two. Each monomial averages to one precisely
when each original bond occurs evenly, and otherwise averages to zero.
All surviving coefficients are nonnegative. In (6) the expansion retains
only closed subsets avoiding its 3V deleted plaquettes. At A_flat all
those terms remain, and all new terms are nonnegative. Therefore
$$
Q_\beta(A_{\rm flat})\ge
 \cosh(\beta)^{3V}\,Q_\beta(A_{\rm zero}).                 \tag{8}
$$
Only these two actual configurations use the nonnegative-coupling
expansion; general A may be frustrated as the archive already proves.

The finite center average is continuous and strictly positive on the
compact original link space. Its pushforward reference has full support.
Thus (8) is an essential-range obstruction for every N>=3:
$$
\boxed{\quad
a\le\bar w_\beta\le b\ {\rm a.e.}
\ \Longrightarrow\
{b\over a}\ge\cosh(\beta)^{3V}
=\left({N^8+1\over2N^4}\right)^{3V}\ge N^{9V}.
\quad}                                                   \tag{9}
$$
The last inequality uses N>=2. The same original regulator and mass are
used at both fields. No change of temporal fermion seam, source radius,
gauge action, or reference normalization is involved.

## 4. Exact location of the signed-loss certificate failure

For any normalized w in [a,b] and real P,
$$
E(wP)\ge a\,E P-(b-a)E(P_-).                             \tag{10}
$$
This is the lambda=0 instance of the proposed sharp normalized-box
formula with f=-P. A positive lower bound by this particular one-sided
loss estimate needs
$$
{E(P_-)\over EP}<{1\over b/a-1}.
$$
For the center-averaged actual law, (9) forces the sufficient threshold
to be no larger than
$$
{1\over N^{9V}-1}.                                      \tag{11}
$$
This identifies a genuinely extensive missing *relative negative loss*;
an unweighted probability or a change of normalization cannot supply it.

At the inherited N=432 mass, select the P05 comparator with alpha=4/7,
c0=49 and the unchanged canonical radius r=1/2. Its already-certified data
are EP>=d0=4*10^{-19} and M<=1 pointwise, hence
E(P_-) <= (1-d0)/2. No old finite-box calculation is rerun here. Substituting
only those data into (10) gives a certified expression whose value,
divided by a, is at most
$$
d_0-(N^{9V}-1)(1-d_0)/2<0.
$$
Indeed N^{9V}>=3 already suffices, because 2d0-1<0 exactly. This is an
explicit failure of combining that existing guarantee with this global
density-box / lambda=0 route. It is not a negative physical denominator:
the original transfer still proves that denominator positive.

A nonzero optimizing lambda may be substantially better. The exact
formula still needs the actual one-sided signed tail
E[(-P-lambda)_+] under the stated positive reference; no conclusion about
that optimum follows from wide density range alone. Likewise the ratio
route needs the actual tails of M-rP, at the same r and witness. We do
not replace either tail by a finite surrogate distribution.

## 5. All physical sources and the remaining route

Canonical P and M descend to A, including exact physical zeros and
complete saturation, so (1) remains exact with bar_nu_0 and bar_w_beta.
For a physical source dictionary whose coefficients depend on fundamental
plaquettes or contacts, center invariance must not be assumed. Keep its
complete original envelope divided by p_c, denoted M_T(sigma R), and
define instead
$$
\bar M_{T,\beta}(A)=
 { \sum_\sigma e^{\beta\sum_p\tau_p(d\sigma)_p}
                 M_T(\sigma R(A))
  \over
   \sum_\sigma e^{\beta\sum_p\tau_p(d\sigma)_p} } .
$$
Then E_nu0(w_beta M_T)=E_bar_nu0(bar_w_beta bar_M_T,beta) exactly.
This conditional quantity retains every original row, contact and
degree; no unproved bound on it is supplied here.

The new results are (4), (8)-(9), and the resulting quantitative
one-sided-loss requirement (11). The inherited center disintegration
already preserves Z, Z_abs and the negative sector exactly. Our range
bounds quantify why center-only conditioning does not furnish
volume-uniform likelihood endpoints. A useful new split must exploit
correlations across adjoint backgrounds or directly bound the signed
tails together with the full source envelope. None of these statements
asserts growth of the physical total variation, root identification,
uniform source integrability or C14 closure.

## Exact CPU checks and provenance

Run from this directory:
~~~sh
python3 -I -B verify_obstruction.py
~~~
The new verifier checks exact quaternion commutators, original torus
plaquette incidence and center dressing, closed-character parity,
rational density factors at beta=4 log N, and the exact failed signed-loss
threshold. It evaluates no Haar integral and reruns no old positive or
negative finite-box certificate. The all-volume conclusions follow from
the written algebra and continuity argument, not extrapolation of tests.

Inherited inputs at 84406798:
- ../ramp_lift.md and ../witness_budget.md;
- n1/research/shaoyang-verified-evidence-20261126/C14/
  c14_adjoint_conditional_sign_obstruction.md;
- the same archive's c14_finite_positive_ball_mass.md, for read-six;
- the original mass normalization and unchanged thermal transfer.
