# A spin-sensitive form bound for the two-plane Cartan field

This calculation uses the signed scalar shifts of the charge $-2$ line at $N=20$, in the convention of the preceding `MagneticShift.lean` and the half-angle in `CartanPhase.lean`. Use the label with $M_{01}=M_{23}=1$ and all other upper-triangular entries zero. Each of the four fermion seams is antiperiodic. The argument also works with any holonomy offsets since only the signed shift relations occur. On each oriented plane $(i,j)=(0,1),(2,3)$ these relations read
$$
 U=T_i,\quad V=T_j,\quad UV=e^{-i\theta}VU,\qquad \theta=\pi/200.
$$
Shifts on different planes commute. Hermitian Clifford matrices $\gamma_k$ commute with all shifts, square to $I$, and anticommute at distinct indices. Write $\operatorname{Re}X=(X+X^\dagger)/2$, $C_k=\operatorname{Re} T_k$, $S_k=(T_k-T_k^\dagger)/(2i)$, $L_k=I-C_k$, and $L=\sum_k L_k$. The Wilson convention is
$$
 A=L-I+i\sum_k\gamma_k S_k,\qquad H=\Gamma A,\qquad
 R=|H|=(A^\dagger A)^{1/2}.
$$
The symbol $i$ in scalar factors denotes the imaginary unit. All inequalities below are Hermitian form inequalities on the full finite spin-site space.

## Exact square and pair corrections

Put $t=\tan(\theta/2)$, $a=2t$ and $\epsilon=1-\cos\theta$. For $r,s\in\{-1,1\}$ the signed pair relation gives
$$
 [U^r,V^s]=-irs\,a\,(U^rV^s+V^sU^r)/2
$$
by dividing the difference of the products by their sum at the scalar phase level. The denominator $1+e^{-irs\theta}$ is nonzero. Expanding the trigonometric combinations gives
$$
 [C_i,S_j]=-ia\operatorname{Re}(S_i C_j),\quad
 [S_i,C_j]=-ia\operatorname{Re}(C_i S_j),\quad
 [S_i,S_j]= ia\operatorname{Re}(C_i C_j).
$$
Set $J=i\gamma_i\gamma_j$, a Hermitian involution. Since $L_k^2+S_k^2=2L_k$, the diagonal terms of $A^\dagger A$ cancel against $-2L$. The contribution of an unordered pair beyond $I$ is
$$
 \{L_i,L_j\}-i\gamma_j[C_i,S_j]+i\gamma_i[S_i,C_j]
       +\gamma_i\gamma_j[S_i,S_j].
$$
Here $\{X,Y\}=XY+YX$. On different planes only the anticommutator remains and is positive, since the two $L$ factors commute and are positive. On a magnetic plane the contribution is $\{L_i,L_j\}+aP$, with
$$
 P=\operatorname{Re}(J C_i C_j+\gamma_i C_i S_j-\gamma_j S_i C_j).
$$

Let $F=U-I$. The identity $(U^\dagger C_j U+U C_j U^\dagger)/2=\cos\theta\,C_j$ gives
$$
 \{L_i,L_j\}=\tfrac12(F^\dagger L_j F+F L_j F^\dagger)-\epsilon C_j
       \ \ge -\epsilon I.
$$
Define the unitaries $W=C_i+i\gamma_i S_i$, $Z=C_j-i\gamma_j S_j$, and $Q=WJZ$. Indeed $C_k^2+S_k^2=I$ and $[C_k,S_k]=0$. Expanding $Q$ adds exactly $i S_iS_j$ to the expression inside the Hermitian part defining $P$. Its Hermitian part is $(i/2)[S_i,S_j]=-t\operatorname{Re}(C_iC_j)$. Hence
$$
 P=\operatorname{Re}Q+t\operatorname{Re}(C_iC_j)
 \ \ge \operatorname{Re}Q-tI,
$$
using $\|C_i C_j\|\le1$. Summing the two planes and dropping only positive cross terms, define
$$
 B=\sum_{\rm planes}(I+\operatorname{Re}Q),\qquad
 b=2\big(a(1+t)+\epsilon\big).
$$
Then
$$
 0\le B\le4I,\qquad H^2\ge(1-b)I+aB.
$$
Reversing the sign of the magnetic relation changes the spin convention. This calculation uses charge $-2$ and the positive displayed flux entries.

## Spin comparison and square root

Put $p=\sum_{\rm planes}(I+J)/2$. For each plane set $Y=I+Q$, $E=(W-I)J$, $F'=WJ(Z-I)$. Then $E+F'=Q-J$ and $Y-(E+F')=I+J$. With $|X|^2=X^\dagger X$, one has $|Y|^2=2(I+\operatorname{Re}Q)$, $|E|^2=2L_i$, $|F'|^2=2L_j$ because $J$ commutes with $C_i$. Applying the parallelogram identity twice gives
$$
 I+\operatorname{Re}Q-\tfrac12(I+J)+2(L_i+L_j)
  =\tfrac14\big(|Y+E+F'|^2+2|E-F'|^2\big)\ge0.
$$
Thus $B\ge p-2L$. The least spin penalty occurs when both $J$ eigenvalues are $-1$. The projections on the two planes commute, so $p$ counts the number of plus signs on simultaneous eigenspaces.

The scalar bounds $a\ge 15/1000$, $b\le33/1000$ imply
$$
 (983/1000+(7/1000)x)^2\le1-b+ax\qquad (0\le x\le4)
$$
by $x^2\le4x$. Apply the scalar inequality to $B$ by the spectral theorem. Taking positive square roots by the Löwner–Heinz inequality yields
$$
 R\ge(983/1000)I+(7/1000)B
 \ge(983/1000)I+(7/1000)p-(14/1000)L.
$$
This argument needs no commutation of $B$ with $H$ or $R$. For a normalized zero of the half-overlap $D=(1+A R^{-1})/2$, the unitary $A R^{-1}$ and its adjoint both act by $-1$. Hence $A^\dagger\psi=-R\psi$ and $\langle R\rangle=1-\langle L\rangle$, so
$$
 986\langle L\rangle+7\langle p\rangle\le17.
$$
The estimate by itself gives no zero-mode existence or multiplicity.

`FormConstants.lean` checks the scalar constants, and `FormSpin.lean` proves the abstract spin inequality and pair range. `check_form.py` checks the noncommutative polynomial identities by normal ordering over the rational function field in $t$. The displayed derivation explains the application of these ingredients to the two-plane Wilson square.
