# Flat holonomies and a test of the proposed sector inference

This is a finite supplement to #1655. All repository line references use
[main 2132234](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research).
In `overlap_adjoint_20261205/`, use `overlap_spin_regulator_dec25.md` lines 17–114 for the four real AP signs, orientation and index transfer, and `nonabelian_center_index.md` §§3–5 for A09. In `overlap_d11_nonexact_center_flux_20261226/`, use `anchors.md` lines 1–108 for the support, six periods and flat spectra, and compare `check_flux.py` lines 66–146 for the two earlier matrix examples. The rank-two flat classification was already given in `independent_volume/anchors.md` §1 of that packet. Here we rederive it in row-space form and check it exhaustively. A separate test of the logical inference uses a different gauge weight explicitly indicated below.

## Which flat fields have zero modes?

Let the side be even $N\ge2$ in all four directions. Order the periods of a closed binary face field $B$ as $12,13,14,23,24,34$ and write $b$ for the associated $4\times4$ alternating matrix over $\mathbb F_2$. Its Pfaffian modulo two is $h$. The ranks $0,2,4$ have multiplicities $1,35,28$, respectively. Only rank four has $h=1$.

Here flat means every corrected face is exactly one. On the cube cut open along all seams, parallel transport in the adjoint is then path independent by interchanging neighboring steps and cancelling inverse pairs. In this frame the only nontrivial transports are constant adjoint wraps. Lift them to $Q_i\in SU(2)$. The commutator of two wraps equals $(-1)^{b_{ij}}$ by multiplying the plaquettes of the corresponding coordinate square transported to one base point. All such plaquettes are central. Changes of the individual lifts preserve this commutator.

If some $b_{ij}=1$, conjugation by either of $Q_i,Q_j$ takes the other to its negative, forcing both traces to vanish. These are perpendicular imaginary unit quaternions since their anticommutator vanishes. Rotate them to $I,J$ with $I,J,K=-i\sigma_{1,2,3}$ in order. Each other lift is an eigenvector of both conjugations. The four simultaneous real eigenlines are spanned by $1,I,J,K$. Thus modulo center the wraps are vectors $v_i\in\mathbb F_2^2$ with
$$
 b_{ij}=\det(v_i,v_j).
$$
Conversely any rank-two alternating form has this presentation. Quotient by its radical and take a symplectic basis of the two-dimensional quotient. Placing the corresponding lifts on outgoing wraps realizes the double-wrap representative. A rank-four label cannot be flat.

Each of the three color axes corresponds to a nonzero $w\in\mathbb F_2^2$. Its adjoint sign vector has bits $\det(v_i,w)$. These are precisely the three nonzero vectors in the row space of $b$ since the $v_i$ span. The AP vector $a=(1,1,1,1)$ adds to each of them. From the mass-one Wilson symbol with $u=-1+\sum_i(1-\cos p_i)$ and $r^2=u^2+\sum_i\sin^2p_i$, the squared singular value of the half overlap is $(1+u/r)/2$. It vanishes exactly at momentum zero, hence only for the all-periodic combined character. Therefore on **every** rank-two flat representative
$$
 \dim_{\mathbb C}\ker D=4\,\mathbf 1_{a\in\operatorname{row}(b)}.
$$
The row space determines the form because the radical is its annihilator and the two-dimensional quotient has a unique nonzero alternating form over this field. Seven two-planes contain $a$, one per line in $\mathbb F_2^4/\langle a\rangle$. The corresponding strings are
`001011 010101 011110 100110 101101 110011 111000`.
The other 28 rank-two flat cases are invertible. At $b=0$ commuting lifts lie in one maximal torus. The neutral color retains AP. Both conjugate charged colors cancel all seams exactly when all four lifts are traceless, giving eight zero slots, otherwise zero.

These are complex kernel dimensions, giving vacuum mass order $q/2$ for one Majorana Pfaffian by the cited D11 input. The source remains the undivided ordered top coefficient of the positive-exponent Grassmann integral, including all $q$ kernel slots. The result supplies no generic nullity or integral on a nonflat support. Already in the original theory A09 forces a zero massless vacuum for odd parity, while the identity neighborhood gives a positive untwisted integral by the cited regulator. No flat representative in the odd classes was needed for that conclusion.

## A positive SU(2) Haar countermodel even for a single magnetic period

This section tests **only** whether link covariance implies equality of integrals. Replace the physical weight for this test alone by
$$
 G_B(t)=\int \prod_p\left(1+t\,(-1)^{B_p}\operatorname{Tr}(U_p)/2\right)\prod_e dU_e,
 \qquad 0<t<1,
$$
with product probability Haar. Every local factor is strictly positive and invariant under simultaneous link signs and the compensating face coboundary. This is a pure gauge test of that symmetry, without any assertion that its coefficients describe the physical $W_\beta$ law.

Put $A=N^2$, $M=6N^4$. In the expansion, Haar center averaging kills subsets with odd incidence at any edge. A surviving subset is a binary two-cycle. In a single orientation it is a union of full parallel planes, by propagation across each edge. Each plane contributes $4^{-A}$ before its flux sign. Indeed each edge occurs once in each orientation, so
$\int U_{ij}\overline U_{kl}\,dU=\delta_{ik}\delta_{jl}/2$
by fundamental orthogonality. This leaves $A$ free vertex indices, $2A$ edge factors of $1/2$ and $A$ trace factors of $1/2$.
Thus retaining just orientation $ij$ gives exactly
$$
 \left(1+(-1)^{b_{ij}}(t/4)^A\right)^A.
$$
The six probes distinguish all 64 labels.

For the displayed isotropic model, any cycle pairing oddly with $B$ must pair oddly with some double-wrap sheet in the decomposition of its class. The $A$ translates obtained by varying the two fixed coordinates are disjoint and cohomologous, since a cut moved one step changes by an exact cochain. The cycle therefore contains at least $A$ faces. At equality all faces have that orientation and constitute a single full plane. It follows that
$$
 [t^A](G_0-G_B)=2A\,\mathrm{wt}(b)\,4^{-A},
$$
where $\mathrm{wt}$ counts the six positive-orientation bits. All earlier coefficients vanish. The absolute tail is at most $2^{M+1}t^{A+1}$ since normalized traces have modulus at most one. At $t=2^{-M-2A}$ this gives $G_0>G_B$ for every nonzero class, including all single periods. The uniform bound here concerns this finite test polynomial only.

## Replay

Run `python3 -I -B diagnostics.py` with Python 3.12.14, standard library only.
At sides 2 and 4 the code builds all cellular incidence matrices, checks both chain compositions, and obtains differential ranks $(15,45,45,15)$ and $(255,765,765,255)$. It checks translated sheets modulo boundaries, periods, all 16 holonomies and 64 flux representatives, single-orientation cycle dimensions, the free-index contractions on all 120 coordinate planes and the tail comparison above. Separately it checks the defining Gaussian-integer matrices scaled by two for the 24 Hurwitz units, the adjoint action and reversed edges, and $16\cdot24^4=5,308,416$ oriented sign cases. Finally it enumerates all $4^4$ Pauli wrap tuples modulo signs and uses the exact $N=2$ symbol on all 192 spin, site and color slots. The code checks finite inputs. The general arguments and Haar identity above are mathematical derivations outside the executable.
