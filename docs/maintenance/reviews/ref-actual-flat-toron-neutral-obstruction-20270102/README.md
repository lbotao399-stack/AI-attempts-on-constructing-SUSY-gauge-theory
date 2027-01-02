# Literal flat-toron obstruction to a deterministic neutral local paired-response bound

This is a counterexample to a *pointwise* inference of a local inverse
or neutral positive paired response from the original weak
plaquette/roof conditions alone. It is NOT a counterexample to the
integrated physical theory, a normalized integrated uniform bound,
or existence of the construction. In fact the raw Berezin density
vanishes at the exactly singular toron; the correct undivided minor
bound continues to hold there.

## 1. Actual doubled raw field and AP momenta

Fix the actual fermion lattice side N, e.g. any N=M*2B>=2
of the selected Step11 periods. The calculation also works for
N=1, but no such small period is needed for the obstruction. The raw side is 2N and
Paper.Functional.fermionLinks takes exactly two links starting at
fineSite(x)=2x+1. Choose every positively oriented raw link in
direction mu to have the same constant SU2 value

    U_raw(r,mu)=exp(i theta_mu sigma_3 / 2),

so the physical fermion transporter is exp(i theta_mu sigma_3).
All raw plaquettes equal identity exactly: the four commuting
constant links cancel. The physical c is positive there and the
literal Wilson factor is its flat factor for every beta. Every
local and global raw plaquette threshold and the fixed absolute
Roof flag test passes, including the actual small support cut.
No independent choice of raw/mid field or changed cutoff.

The fundamental adjoint from Paper.Step01 on the (sigma_1,sigma_2)
color plane is the real rotation [[cos(2theta),sin(2theta)],
[-sin(2theta),cos(2theta)] with charged eigenvectors
v_+=(1,i,0)/sqrt(2), v_-=(1,-i,0)/sqrt(2), eigenphases
exp(±2i theta); its third color v0 is unchanged. Therefore
the literal AP Wilson operator diagonalizes in each charged
color with the effective momenta p_mu ± 2 theta_mu,
p_mu=(2j_mu+1)pi/N, modulo 2pi. One may choose AP cut at
the final periodic index when performing the Fourier calculation:
the actual fixed cut floor(N/2) differs by the exact real
diagonal seam rectification used in the vacuum rare packet.
This sign is constant across all spin/color slots of each site,
so any *same-site* inverse block is unchanged by changing
between these two cuts.

Take theta_mu=pi/(2N) for every direction, except the one
selected direction i where theta_i=pi/(2N)+epsilon/2, with
epsilon real small. For v_+ the AP momentum (-pi/N,...,-pi/N)
has effective momentum epsilon e_i; for v_- the AP momentum
(+pi/N,...,+pi/N) has -epsilon e_i. All other color-momentum
modes at epsilon=0 have nonzero effective momentum modulo 2pi.
This is also true at N=1: the two AP momenta represent the
same periodic p index but distinct charged color eigenspaces.

## 2. Literal inverse singularity in a local neutral pair

For effective momentum z, write

    a(z)=sum_mu(1-cos z_mu)-1,
    B(z)=sum_mu gamma_mu sin z_mu,
    h(z)=sqrt(a(z)^2+sum_mu sin² z_mu).

The original Wilson operator is a+iB (for the exact hopping
convention of Paper.Step02). Its hermitian sign produces
D(z)=(1+(a+iB)/h)/2. At invertible modes direct scalar/Clifford
algebra gives

    D(z)^(-1)=1-i B(z)/(h(z)+a(z)).

The only zero of D(z) modulo 2pi is z=0: h+a=0 requires
all sines zero and a negative, impossible if any z_mu=pi.
At either of the two special modes above, a=-cos epsilon,
h=1, and the inverse minus identity is exactly

    K_+(epsilon)=-i gamma_i cot(epsilon/2),
    K_-(epsilon)=+i gamma_i cot(epsilon/2).

All other inverse modes are uniformly bounded as epsilon→0
at fixed N: they were invertible at zero perturbation, and their
finite analytic denominators remain bounded away from zero.
For the same-site physical inverse matrix entry the Fourier
sum gives the two special singular terms

    -i gamma_i cot(epsilon/2) (P_+-P_-)/N^4,

where P_±=v_± v_±* are the actual color projectors. In the
color 1,2 entry (with physical 1,2 corresponding to Fin3
indices 0,1), (P_+-P_-)_(1,2)=-i. Thus

    G_(x,s,1),(x,t,2)
       = -(gamma_i)_(s,t) cot(epsilon/2)/N^4 + O_N(1).       (1)

Choose direction i=1 of the literal Paper.gamma enumeration.
Its upper/lower entry at spin indices s=0,t=3 is -1. Hence

    G_(x,0,1),(x,3,2)
       = cot(epsilon/2)/N^4 + O_N(1),

which diverges in absolute value as epsilon→0. This is a
fixed local marked support of two chirality-opposite
spin/color pairs on a single actual site, not an all-volume
norm claim. Choosing distinct physical sites is also possible
for appropriate Fourier phases, but the same-site response is
already enough to invalidate the pointwise weak-field bound.

The index on every such toron is zero: at each momentum/color,
Tr_spin gammaFive(1-D(z))=0 by the exact gamma trace identities
Tr gammaFive=Tr gammaFive gamma_i=0. Thus this is an index-zero
accidental zero-mode mechanism, not a mandatory nonzero index
sector. For every sufficiently small epsilon !=0 all modes
are invertible and Step03 gives positive p(D). At epsilon=0
there are two charged zero momenta each with four spin slots,
and the same vacuum Pfaffian vanishes. On these torons its
magnitude tends to zero of order |sin(epsilon/2)|^4 (the
other finite modes remain invertible). This fixed-N statement
does not give a volume-uniform bound on the coefficient.

## 3. Consequence for the actual normalized local response

For pair j=(x,color 1,upper), k=(x,color 2,lower), the
preceding exact neutral paired identity on nonzero p(D) gives

    r_jk(U):=(p_jk(D)-p(D))/p(D)
         = |G_(j,1;k,1)|² + |G_(j,1;k,2)|².

Multiplication of G on the right by the actual C_k is unitary
on the two slots, so this is the same row norm as the previous
M_u,M_v expression. In particular (1) yields a lower bound
asymptotic to 4/(N^8 epsilon²) from the single displayed
entry alone. This pointwise r_jk (NOT the integrated R_jk) is unbounded at fixed lattice side
although EVERY raw plaquette is exactly one and the same
fixed smooth physical weight is positive. Even the essential
supremum for the actual vacuum probability at fixed N is
unbounded: arbitrarily large finite values occur at invertible
epsilon!=0 torons; determinant, inverse and smooth gauge
weight are continuous on a neighborhood of each such toron,
and the positive Haar neighborhood has positive vacuum measure.
There is no measure-zero exception that could give a uniform
pointwise bound.

Therefore one cannot infer a uniform pointwise bound on the
neutral paired response or a full normalized local source
receiver merely from the actual complete weak-read plaquette
condition, even if all such reads pass. A uniform physical
claim must exploit the actual integration/conditional source
rather than an arbitrary disjoint sign or profile estimate.

This does NOT prove an integrated divergence. The same small
vacuum Pfaffian suppresses the singularity before integration,
and the exact undivided local two- and four-letter coefficients
are continuous polynomials. It is fully consistent with the
previous positive local mass majorant and the square-root
vacuum rare inequality; their remaining local integrated
response cannot be removed by a deterministic weak-field
argument. No modification of the physical smooth cutoff,
period or source law is used.

verify.py checks the literal charged eigenphase/free overlap
inverse and leading same-site offdiagonal coefficient for
N=1,2,3,4 with high-precision finite Fourier sums. The
analytic statements follow from the exact two-mode calculation,
not from numerical convergence.
