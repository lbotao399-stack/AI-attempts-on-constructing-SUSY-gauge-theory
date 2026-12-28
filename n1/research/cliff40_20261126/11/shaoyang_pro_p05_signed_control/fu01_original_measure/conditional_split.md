# FU01: a genuine slice reweighting, zero conditional signed loss, and its cost

Human operator: Guo Shaoyang. Author: ChatGPT GPT-6 Astra Pro,
distinct agent /root/fu01_conditional. Input #256:
84406798eefa2d598621201d330361614a3e9d10; #246:
e5bb30e5900fd62b7ee42264d974b0359404d75d; #260:
cdb55837522bedf2bc352cfccf98e98823350bd8.

This note keeps the original Wilson action, one adjoint Majorana field,
Pf(CD)/Pf(C) orientation, periodic gauge/spatial boundary and antiperiodic
fermionic time seam. The physical mass is m=-t, 0<=t<=1/2592, N>=3.
On #260's beta=4 log N witness also impose its negative mass window
t<=min(1/2592,3/(25 log N)). No physical Ward root is located here.

## 1. What is inherited, and what is new here

The positive canonical thermal transfer is inherited from
stage35_followup_20261124/sources/signed_mass_transfer_boundary.md.
The archive already proves a positive antipodal two-slice adjoint marginal
in c14_antipodal_adjoint_marginal.md; taking one multiplier equal to one
already gives its single-slice consequence. The measurement-side insertion
of the actual spatial Wilson action is in
c14_original_spatial_current_contact.md. These facts are not re-claimed.

The new use here is a normalized change of positive reference for the
actual gauge law, with an exact conditional signed-loss cancellation and
an explicit density oscillation. It translates projected positivity into
the signed reweighting interface of #260, retaining the full source
quantity as a separate conditional tail. A spatial center reflection also
gives a precise action-tail bound, including negative-Pfaffian weights.
The original negative open set lies outside the tail controlled this way.

## 2. The genuine normalized change of law

Write the Wilson weight as exp(-beta S), where
S=sum_p(1-Re tr_2 U_p/2). Fix one spatial time slice s and let
A_s be the sum over its three spatial plaquette orientations. Thus

\[
0\le A_s\le 6N^3,\qquad
d\gamma=e^{-\beta S}dU,\qquad
d\gamma_0=e^{-\beta(S-A_s)}dU.
\]

All links are still integrated. The second density is only an auxiliary
reference density, obtained by removing this one spatial action term.
The target d gamma is unchanged.

Let p_c>0 be a specified center-blind comparator, for example the fixed
spatial ramp of #256 with alpha=4/7,c0=49, and keep exactly the same p_c
in both laws. Define

\[
Z_c^0=\int p_c\,d\gamma_0,\quad
\nu_0=p_c\,d\gamma_0/Z_c^0,\quad
q=\mathbb E_{\nu_0}e^{-\beta A_s}=Z_c/Z_c^0,\quad
w=e^{-\beta A_s}/q.
\tag{1}
\]

Then E_nu0(w)=1 exactly. No unknown partition is silently set to one.
For P=p/p_c and M=M_r/p_c, with the unchanged full source radius and
dictionary, the identities are

\[
\mathbb E_{\nu_0}(wP)=Z/Z_c,\qquad
\frac{\mathbb E_{\nu_0}(wM)}{\mathbb E_{\nu_0}(wP)}
 =\frac{\int M_r\,d\gamma}{\int p\,d\gamma}.
\tag{2}
\]

Every original coefficient, exact zero and saturated term remains in M_r.
The discussion below assumes M_r includes the vacuum, so M>=|P|.
For the canonical envelope and the admitted ramp, M<=1 is the inherited
#256 theorem. No such bound is silently assigned to an arbitrary repeated
physical source/contact dictionary.

## 3. Conditional signed loss is exactly zero on this slice

Let F_s be the sigma-field of gauge-invariant spatial-link observations
on the chosen slice. If h>=0 is bounded and F_s-measurable, insertion in
the actual coherent transfer gives

\[
\int h\,p\,d\gamma=\operatorname{Tr}_{\rm phys}(h S_m^N)\ge0,
\tag{3}
\]

where S_m is the positive transfer on the measurement side of the coherent
factorization. Equivalently, a multiplier at the slice middle factor
is J^*hJ on the kinetic side; cyclicity gives (3) with S_m=JJ^*.
The scalar gauge multiplier commutes with the local Fock factors, but
need not commute with S_m. Positivity follows from the trace of
S_m^{N/2}hS_m^{N/2}. In particular it applies to fundamental spatial
Wilson-action functions, which are gauge invariant but need not be
center invariant. The Gauss projection and every canonical Fock state
are retained.

Since d gamma_0 differs by the positive F_s-measurable factor
exp(beta A_s), (3) also holds with gamma_0. Therefore

\[
g=\mathbb E_{\nu_0}(P\mid F_s)\ge0,\qquad
\mathbb E_{\nu_0}[(-g)_+]=0.
\tag{4}
\]

This is a conditional signed-loss statement, not the false assertion
P>=0 on full histories. Indeed E[(-P)_+|F_s] can be nonzero. Conditional
cancellation is performed before applying a slice-measurable weight.

For any such w with 0<a<=w<=b, (4) gives the sharper actual-law bounds

\[
\mathbb E(wP)\ge a\,\mathbb E P>0,\qquad
\frac{\mathbb E(wM)}{\mathbb E(wP)}
 \le 1+\frac ba\left(\frac{\mathbb E M}{\mathbb E P}-1\right).
\tag{5}
\]

To prove the second inequality, M-P>=0, so E[w(M-P)]<=b E(M-P);
then divide by the first bound. Also E P>0: by (3),
int exp(beta A_s)p d gamma >=int p d gamma=Z>0.
The negative-Pfaffian penalty in the general #260 changed-law denominator
is unnecessary for this particular measurable reweighting. The source
cost has not disappeared. The cut-law denominator d_0=E_nu0(P) is a
separate input. The homogeneous #256 bound exp(-E_N) is not assigned to
d_0: a trace with a slice multiplier is not a power-trace comparison,
and T_*<=cT does not imply the required order of their powered diagonals.

More precisely, put H=E(M|F_s) and keep any proposed ratio r. Then

\[
\mathbb E[w(M-rP)]=\mathbb E[w(H-rg)].
\tag{6}
\]

The unknown one-sided quantity for the ratio certificate is
L_r=E[(H-rg)_+], in this specified nu_0, at the actual mass and source
radius. For the exact endpoints from (1), with q_0=e^{-6 beta N^3},

\[
\mathbb E[w(M-rP)]
\le q^{-1}\{q_0(\mathbb E M-r\mathbb E P)+(1-q_0)L_r\}.
\tag{7}
\]

This follows by writing w=a+(w-a), keeping the sign of H-rg in the
first term, and using only its positive part in the second. A successful
bound on L_r could be used directly. No numerical value for L_r is
asserted here.

## 4. Actual endpoints and a sharp obstruction for range-only use

Equation (1) gives q_0<=q<=1, hence the explicit safe interval

\[
e^{-6\beta N^3}\le w\le e^{6\beta N^3}.
\tag{8}
\]

The actual endpoints are a=q_0/q and b=1/q. For even N>=4, both endpoints
are essential extrema under nu_0 and

\[
\frac ba=e^{6\beta N^3}.
\tag{9}
\]

To see sharpness, use all fundamental links equal to I for A_s=0.
For the other endpoint put, on slice s only,

\[
U_i(x)=(-1)^{\,\sum_{j<i}x_j}I,\quad i=1,2,3.
\tag{10}
\]

Even N makes the formula periodic. Every spatial plaquette on that slice
is -I, so A_s=6N^3. Every adjoint link in (10) is still I: neither the
physical fermion matrix nor its center-blind comparator acquires a sign
change from these central multipliers. All remaining gauge weights and
p_c are strictly positive at finite beta; every neighborhood has positive
nu_0 measure. Continuity of A_s proves the essential-extremum assertion.
No isolated point is assigned positive Haar probability.

On beta=4 log N, the exact endpoint ratio in (9) is

\[
N^{24N^3}.
\tag{11}
\]

At the original N=432, this is exactly
432^1934917632. Thus this natural removal of a slice's gauge action,
followed by a range-only estimate, has an enormous genuine cost already
at that physical regulator. This is not an estimate of the actual ratio
in (2), and not a lower bound on total variation. It is an obstruction
to using only the stated density extrema. Keeping q rather than bounding
it cannot remove b/a in (9).

## 5. An original-law one-sided tail, and the remaining low-action sector

Now let A=sum_s A_s be the total spatial action, so 0<=A<=6V,
V=N^4. For even N, apply the center signs in (10) on every time slice,
and leave temporal links unchanged. This Haar-preserving involution R
flips every spatial plaquette and preserves every temporal plaquette:

\[
A(RU)=6V-A(U),\quad (S-A)(RU)=(S-A)(U).
\tag{12}
\]

All adjoint links, p, and p_c are unchanged. Hence for the original
positive law nu_c=p_c exp(-beta S)dU/Z_c and any nonnegative
center-invariant integrable G,

\[
\mathbb E_{\nu_c}[G;A\ge3V+x]
 =\mathbb E_{\nu_c}
 [G e^{-\beta(6V-2A)};A\le3V-x]
 \le e^{-2\beta x}\mathbb E_{\nu_c}[G;A\le3V-x],
\quad 0\le x\le3V.
\tag{13}
\]

This is a real physical-law tail, with the common normalizer retained.
It applies to G=1, G=(-P)_+, and the original canonical M.
For beta=4 log N its suppression is N^{-8x}. A full source dictionary
need not be center invariant: its literal transformed coefficient and
contact map must remain in the first equality. We do not extend the
G=M statement to an arbitrary dictionary.

The tail controls high spatial action only. The inherited #256 negative
open-set certificate, not rerun here, has gamma=9/10^14,
epsilon=9/3200000000000000 and eta=3/20000. Its neighborhood has negative
p and every plaquette distance bounded by eta'=eta+4epsilon, whence

\[
A\le\frac32 V(\eta')^2
 <\frac{3V}{80000000}.
\tag{14}
\]

Thus it lies strictly in the low-action part left uncontrolled by (13).
It has positive Haar measure and strictly positive negative-loss weight.
For the fixed ramp and the entire inherited mass interval
[t0-gamma/4,t0+gamma/4], put u_max=t0+gamma/4+49/V. The inherited gap,
Haar-ball and action bounds give the explicit lower contribution

\[
\mathbb E_{\nu_c}[(-P)_+;\ A<3V/80000000]\ \ge\
e^{-3\beta V(\eta')^2}
\left(\frac{\gamma}{2(8+2u_{\max})}\right)^{6V}
\left(\frac{\epsilon^3}{12}\right)^{4V}>0.
\tag{15}
\]

Only p_c's global bound Z_c<=(8+2u_max)^(6V) is added here.
Equation (15) identifies a surviving physical low-action sector; its tiny
lower bound does not refute any desired uniform upper estimate.
In particular neither (13) nor (15) supplies L_r in (7), an overlap
quantile for g, or a cutoff-uniform negative-sector mass.

## Verification and scope

verify_conditional_split.py checks new integer center geometry, periodic
seams, exact central adjoint invariance, the stated N scaling, and the
rational placement of the inherited negative neighborhood below the tail
threshold. It never reruns an old Pfaffian or finite-box positive example.
The positivity and tail results are analytic statements about the original
integral, not conclusions extrapolated from the geometry checks.

This supplies a valid conditional sign cancellation and a genuine
one-sided weighted action tail. It does not break the spatial ramp cost
for the complete C14 source norm. Two separate quantities remain:
the conditional source excess L_r under the specified cut-law nu_0,
and the low-spatial-action source/negative loss under the original nu_c.
Their identification or comparison has not been proved. Both must retain
the prescribed physical dictionary and mass. No C14 closure or cross-scale
theorem is claimed.
