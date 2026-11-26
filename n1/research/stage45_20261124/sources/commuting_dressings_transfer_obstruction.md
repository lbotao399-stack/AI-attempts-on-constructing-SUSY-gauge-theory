# Commuting bosonic dressings do not give a universal thermal CAR bound

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, source subagent
`/root/quartic`. Task and input are recorded in `work_packet.md`.
This is an exact finite-dimensional counterexample to a proposed abstract
estimate. It does not replace the Wilson theory by this auxiliary model and
does not assert a failure of the desired Wilson estimate.

The earlier
[signed-mass boundary](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)
already excludes arbitrary operator-valued unitary coefficients in a CAR
row bound. Here the dressing coefficients are mutually commuting bosonic
multiplication operators. They commute with every equal-time fermion.
The transfer is strictly positive and preserves fermion parity. The
normalized counterexample uses distinct fermion times, so no coincident
contact is omitted.

## 1. Complete finite Hilbert space

Let \(M\ge1\) be an integer. Use the full tensor product of
\(L^2(\{-1,1\}^M,2^{-M})\) and the full Fock space of \(M+1\) fermion
modes. Its dimension is \(2^{2M+1}\). Let \(g_i\) multiply a bosonic
function by its \(i\)-th coordinate. Thus
\[
g_i=g_i^\dagger,\qquad g_i^2=I,\qquad
[g_i,g_j]=[g_i,c_j]=[g_i,c_j^\dagger]=0.                 \tag{1}
\]
The annihilation operators \(c_0,\ldots,c_M\) satisfy the full canonical
anticommutation relations. Write \({\bf1}\) for the constant bosonic unit
vector and \(|0\rangle\) for the fermionic vacuum. The following complete
space vectors are mutually orthonormal:
\[
\Omega={\bf1}\otimes c_0^\dagger|0\rangle,\quad
w={\bf1}\otimes|0\rangle,\quad
v_i=g_i{\bf1}\otimes c_0^\dagger|0\rangle,\quad
u_i={\bf1}\otimes c_i^\dagger|0\rangle.                 \tag{2}
\]
No state is removed from the tensor product.

Define the transfer on that whole space by
\[
\begin{split}
T={}&\frac14I+\frac34|\Omega\rangle\langle\Omega|
       +\frac14|w\rangle\langle w|\\
 &+\frac14\sum_{i=1}^M\bigl(
 |v_i\rangle\langle v_i|+|u_i\rangle\langle u_i|
 +|v_i\rangle\langle u_i|+|u_i\rangle\langle v_i|\bigr).
\end{split}                                                   \tag{3}
\]
It has eigenvalue \(1\) on \(\Omega\), eigenvalue \(1/2\) on \(w\),
eigenvalues \(3/4,1/4\) on each two-dimensional span of \(v_i,u_i\),
and eigenvalue \(1/4\) on every remaining vector. Consequently
\[
\frac14I\le T\le I,\qquad [T,(-1)^F]=0,                         \tag{4}
\]
and for every positive integer \(n\),
\[
\operatorname{Tr}T^n
=1+M(3/4)^n+(1/2)^n+(2^{2M+1}-M-2)(1/4)^n.                    \tag{5}
\]

## 2. Frozen rows and the actual time-separated word

Use the self-adjoint Majorana operators
\(\chi_i=c_i+c_i^\dagger\), \(1\le i\le M\). They obey
\(\chi_i\chi_j+\chi_j\chi_i=2\delta_{ij}I\). For each bosonic configuration,
\[
\left(\frac1{\sqrt M}\sum_{i=1}^M g_i\chi_i\right)^2=I,\qquad
\left\|\frac1{\sqrt M}\sum_{i=1}^M g_i\chi_i\right\|=1.           \tag{6}
\]
Thus the complete coefficient row has Euclidean norm one and its
equal-time CAR norm is exactly one.

Insert a genuine transfer interval between the dressing and the fermion:
\[
A=\frac1{\sqrt M}\sum_{i=1}^M\chi_i T g_i.                       \tag{7}
\]
Since \(Tg_i\Omega=v_i/2+u_i/4\),
\[
A\Omega=\frac1{2\sqrt M}\sum_{i=1}^M
      g_i{\bf1}\otimes\chi_i c_0^\dagger|0\rangle
       +\frac{\sqrt M}{4}w.                                   \tag{8}
\]
The \(M\) vectors in the sum are orthonormal even states. They are
orthogonal to \(w\) and to every vector used in the nonconstant part of
(3), so \(T\) acts on them by \(1/4\). Therefore
\[
\langle\Omega,A^\dagger T A\Omega\rangle
       =\frac1{16}+\frac{M}{32}.                              \tag{9}
\]
The extra central \(T\) separates the two fermion insertions. In particular
the exact word is
\[
A^\dagger T A
=\frac1M\sum_{i,j=1}^M g_i T\chi_i T\chi_j T g_j;               \tag{10}
\]
no equal-time replacement or missing contact is used.

Take \(n=8M+3\). Every other eigenvalue of \(T\) is at most \(3/4\), and
\[
\begin{split}
\operatorname{Tr}T^{8M+3}
&\le1+2^{2M+1}(3/4)^{8M+3}\\
&=1+\frac{27}{32}\left(\frac{6561}{16384}\right)^M<2.
\end{split}                                                   \tag{11}
\]
The numerator below is nonnegative term by term in an eigenbasis of
\(T\), because \(A^\dagger T A\) is positive. Keeping its \(\Omega\)
term gives the exact lower bound
\[
\boxed{\quad
\frac{\operatorname{Tr}(T^{8M}A^\dagger T A)}
     {\operatorname{Tr}T^{8M+3}}
\ge\frac{M+2}{64}.
\quad}                                                        \tag{12}
\]

Equation (12) is an ordinary positive thermal trace with the same
denominator and the same total number of transfer factors. Equations
(1), (4), and (6) hold simultaneously. A constant bound deduced solely
from those properties is therefore false.

## 3. Scope for the physical source problem

The construction retains the full auxiliary bosonic and fermionic
spaces. It makes no assertion about Wilson locality, Gauss's law, the
specific Wilson transfer matrix, or the actual forest path geometry.
Those additional properties could supply the missing estimate.

The obstruction rules out the inference
\[
\text{commuting bosonic unitary rows}
\;+\;\text{positive thermal transfer}
\;+\;\text{equal-time CAR}
\ \Longrightarrow\
\text{uniform multitime dressed-row norm}.
\]
For the actual construction, a useful alternative is to integrate all
ultraviolet variables first and prove a small complete activity bound
for the physical terminal density and its entire source dictionary.
Then its normalized terminal expansion must be controlled directly;
the counterexample does not obstruct such a Wilson-specific argument.
