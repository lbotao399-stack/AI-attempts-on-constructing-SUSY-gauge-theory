# From a local stress action to every spin and colour

## Fixing translations by the lift of inversion

First use the separated quotient in a parallel frame.
On a central colour the physical current is the free
one from [the normalization](line.md). Its two
single-contraction actions square to twice translation
on the letters, also on polynomials by the graded rule.
For the equal-chirality action on its current contract
on a sphere as in (2) there. The purely chiral gradient
is an improvement. Equivalently on free fields repeat
(1) of [the multiplet calculation](multiplet.md)
with the two chiral mass squares now of one colour.
There are no three-letter terms through weight four
in its **two-letter** action, since a single hit
leaves two letters and a double hit is zero on
the sphere. The two-letter spaces, equations,
Clifford contractions and detector tests are
exactly those in that calculation. The free
gamma trace vanishes so $r=\bar r=0$ there.
The resulting tensor has the translation action
on each letter by the single-contraction formula.
This proves its angular test by the last part of
[the same calculation](multiplet.md). Sum in an
orthonormal central frame. Both the quadratic
actions and the sums are independent of that frame.

Take the sum of all $\Theta$ including every simple
copy. The absence of mixed incidence coefficients
on independent copies follows from (4) of
[the reduction](reduction.md) and factorization
on the reference. For a simple current and a pure
central current this factorization also follows by
independent Wick evaluation with no connecting
edge. At separation on a mixed one-position
field one can use the [single-position change](factors.md)
and test smooth central edges outside its shell.
In particular the tensor acts on each constituent
tensor by itself. This gives the first local angular
test and the free limit of the full tensor. It
does not require generation of the invariant
algebra by a small number of quadratic fields.

Use the reversal of all four axes as in
[the inversion argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/inversion.md).
For an infinitesimal rotation $A$ (a real skew matrix),
write $m_A$ for the action of the linear multiplier
$Ax$ on the stress current and $D_v$ for the actual
directional derivative in the direction $v$.
For the local equations use the convention that
$A_{\rho\sigma}$ sends the $\rho$-axis to the
$\sigma$-axis. The shell brackets are
$$
 [m_A,m_B]=m_{[A,B]},\qquad
 [m_A,p_v]=p_{Av},\qquad [m_A,D_v]=p_{Av},\qquad
 [D_v,p_u]=0 .
$$
Indeed the difference of the two annuli encloses
only the middle stress. With $h=\nabla f$ and
$b=v+Bx$ its two intrinsic terms are
$\Theta(Ah,b)+\Theta(h,Ab)$. Integration of the
orbital derivative subtracts
$\Theta((Ax)\cdot\nabla h,b)+\Theta(h,BAx)$.
Since $(Ax)\cdot\nabla h=\nabla((Ax)\cdot h)+Ah$,
the gradient part vanishes by exterior conservation
and symmetry, leaving the first two brackets. For
the third differentiate (1) of [the shell formula](line.md)
on the enclosed field. The extra term differentiates
$Ax$. The fourth follows by an unchanged plateau.
Jacobi now gives $[p_{Av},p_u]=0$ for every $A,v,u$.
Consequently $X_v=D_v-p_v$ commutes with every
intrinsic $\Sigma_A$ between consecutive tops.

Choose the equivariant comparison coordinates of
[the scaled tests](multiplet.md) at tops $w,w+1$.
The intrinsic matrices converge to the ordinary
free action there. Indeed the angular factor cancels
the test derivative cost in the same scaled
detecting systems. Subtract the shell on the test
multiplied by $Ax$ before taking this limit.
The statement applies also to a mixed input by
the smooth separated comparison of
[the central legs](factors.md). The common scalar
power at each top cancels in this endomorphism.
The matrix $Z$ of $X_v$ in these coordinates
intertwines the two products $T_w,T_{w+1}$ of
the exponentials through angle $\pi$ in planes
12 and 34. Their limits $U_w,U_{w+1}$ act by
the lifted inversion, with product of the four
gammas on each spinor. Exact discrete covariance
of the local rules on the reference gives
$U_{w+1}Z=-Z U_w$ since inversion negates $v$.
In free invariant norms this proves
$$
 2\|Z\|\le
    \big(\|T_{w+1}-U_{w+1}\|+\|T_w-U_w\|\big)\|Z\|.
$$
The right coefficient is eventually below two,
so $p_v=D_v$ exactly. This works in all the
invariant spaces including a symmetric colour
cubic, a tensor odd under a diagram, or a mixed
word. The reference provides the algebra on
the open components. Its transfer to the other
returns uses common contact coefficients and
requires no inversion symmetry of their individual
holonomies.

## Integration on one position

Subtract the actual orbital action from the first
bracket. It acts on test functions by $-(Ax)\cdot\nabla$
and commutes with constant label matrices. Thus
$[\Sigma_A,\Sigma_B]=\Sigma_{[A,B]}$ in each finite
top. Integrate on the simply connected group
$\operatorname{Spin}(4)$. In the comparison coordinates
the group action converges uniformly to the free one,
by covering the compact group with bounded products
of exponentials. Averaging its product with the
inverse free action in normalized Haar measure gives
an intertwiner tending to the identity. It commutes
with the signed lifts since these conjugate both
actions by the same conjugation of the group.
Thus the integrated action on every signed lift
is the original one, including fermionic parity.
The same uniqueness of integration gives the
restriction to all lower tops, diagram covariance
and the reflection intertwiner. In particular the
spin block is the Dirac action and an ordinary
transpose-contracting test transforms by its
inverse transpose.

So in centered separated classes the mixed bracket
is the derivative with coefficient one in the
intermediate units and two on the physical charges.
The equal-chirality brackets are zero. The
translation and spin actions have now been identified
locally. An actual angular Ward identity of a
four-space state still needs its boundary and
all its coinciding terms.
