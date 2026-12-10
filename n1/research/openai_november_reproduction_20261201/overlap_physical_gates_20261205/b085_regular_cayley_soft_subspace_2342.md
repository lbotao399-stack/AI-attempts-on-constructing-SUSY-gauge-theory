# B08.5: regular Cayley coordinates on a true soft cluster

Dec 10 23:42 UTC. This removes the principal phase branch from a
fixed, separated soft cluster of the actual physical overlap path.
It does not assume the whole spectrum stays away from +1, does
not flatten the link dependence, and earns no score.

Let V(t) be the literal overlap unitary along an actual admissible
link two-jet. Suppose an arc around -1 of opening strictly less
than pi is separated from the complementary spectrum along the
local path. Use its actual Riesz projection P(t). The orthogonal
Kato transport W'= [P',P] W, W(0)=I, trivializes that subspace:
    P(t) W(t)=W(t) P(0).
All expressions below live on P(0). Write
    U=W* V W |_{P(0)},   X=-i(I+U)(I-U)^-1.
X is Hermitian with regular denominator across U=-1; the only
Cayley denominator pole is at +1, outside this arc. Require a
genuine spectral cluster separation to differentiate W; it is a
hypothesis on the original host, not an assumption about the gas.

For eigenvalues x=cot(theta/2), even on both sides of theta=pi,
the physical squared singular eigenvalue is s=x²/(1+x²).
More generally for D_a=a I+(1-a)D the true eigenvalue of
D_a*D_a on this subspace is (x²+a²)/(1+x²).
Therefore for physical masses a and b the exact soft portion of
the log absolute Majorana Pfaffian contrast is

    F_soft = (1/4) Tr(log(X²+a²)-log(X²+b²)).

The denominator 1+X² cancels *without* a background approximation.
Here a,b are the literal masses, not a regulator shifted by field
dependence. Values a=0 are taken only on invertible X. At a low
crossing keep the underlying polynomial determinants/cofactors,
rather than the logarithm.

The first two derivatives of X in the transported frame can be
computed without a singular low inverse. Put Z=(I-U)^-1. Then
    X'  = -2i Z U' Z,
    X'' = -2i Z U'' Z - 4i Z U' Z U' Z.
Both are Hermitian for a physical unitary path. U',U'' must be
formed from W*VW including transport; these formulas do not
discard acceleration. The arc cap bounds ||Z|| by an absolute
constant, so a root cluster branch does not cause a hidden
singularity in the coordinates. Any small separation from the
hard arc affects P' and P'' via the true Riesz resolvents, and
any assumption on their sizes must be paid.

For a=0 and invertible X, setting lambda=b², the exact derivative
has scalar slope g(x)=lambda/[2x(x²+lambda)]. In an eigenbasis the
quadratic coefficient (for each ordered pair) of
d² Tr[f(X)] is
    g^[1](x,y)
      = -lambda (x²+xy+y²+lambda)
           / [2 x y (x²+lambda)(y²+lambda)].
At equal sign it is negative, and at opposite sign positive.
Thus the positive cross-branch terms from the 23:12 angular
calculation are intrinsic *signed low response*, now visible in
regular Hermitian coordinates. The acceleration term
Tr[g(X) X''] is independent and no sign follows by throwing it
away. Formula extends to equal x by continuity, but not through
x=0.

For marked calculations carry the original external legs
through W and differentiate them and all coefficient spaces. An
unmarked spectral decomposition alone gives no mark transfer.
The useful distinction for the native estimate is real soft
resolvent poles (including opposite sign pairs) versus ordinary
separation costs in the moving spectral boundary. Neither a soft
source norm nor prevalence of separated clusters is proved here.
