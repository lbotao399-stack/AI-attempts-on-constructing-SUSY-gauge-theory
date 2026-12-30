# Local logarithm and the two wave operations

Use [README](README.md). Distinguish the log of the occupied
coefficient at a **fixed pair** from the connected logarithm
of regular activities **after** the joint integral. Neither
uses the empty microscopic pairing. We first give an explicit
additive disk, separate from the word disk in Pairs.

## 1. The positive coefficient at zero wave

At the first step put $P_f=P_1(V_f)$ for the bare positive
Wilson band on the compatible links and $H=P_L(U_*)$ for the
output band. Here subscript 1 denotes width. Use the real,
spin-blind four-box column of A/stationary 50–62 including
its paths and $L^{3/2}$ row mass. The retained row is
$R=(A_F(1+C_{s+1}),A_G)$ of A/determinant (1),(3),
where $C_J=0$. Write $\Pi=P_f\oplus(1-H)$.
Keep the actual assigned $U_*$ and the smooth clip in the
tree gauge of **raw** fine links even after deleting tests.
The auxiliary tree need not be the integration tree. Use
the caps of Pairs/charts (15) on the full compatible pair.
On lifted edges use the signs of Odd/charts 69–116.
The identity $q_{Ln}=q_n\circ{\rm cell}$ makes the replica
and straight-link comparison meaningful on the cover.

Here are sufficient estimates for taking the log on this pair.
Let $Z=R\Pi R^\dagger$ and $Z'=1-\Pi+\Pi R^\dagger R\Pi$.
At zero wave the free Grams have spectrum in $[cL^{-2},C]$
by A/ends (4) and the column sums. Choose a contour in the
positive half-plane with clearance $c'L^{-2}$ surrounding
the enlarged real spectral interval, of bounded length,
and use the real lower interval $[0,cL^{-2}/2]$ for the
two rank tests. Use A/curvature (2)–(6) on the physical
charts. On a weak bare field the Wilson resolvent uses a
free contour and transported parametrix with $O(\epsilon)$
error, and at greater width the transported involution
has square error $O(\epsilon)$. Here
$\epsilon\le c_1^{\rm cap} L^{-200}$ controls corrected
curvatures and straight links. The coarse straight path
and sorted displacement are retained. Two paths of
total length $d$ between the same lifted endpoints differ
by at most $C\epsilon(1+d)^2$ in adjoint norm by adjacent
swaps and coarse comparisons. Each swap uses the corrected
face and the AP signs coincide. No filling is a new read.

In cell coordinates the free resolvent has strip width
$c''/L^2$ and norm $CL^2$ by the bounded first symbol
derivatives and the real gap to the contour. Summing
over offsets and the four cell displacements costs
$CL^{12}$, hence the direct lifted resolvent costs
$CL^{14}$ with length weight $e^{c_0d/L^3}$ after reducing
$c_0$. With two extra length powers the extra cost is
$CL^6$. For either Gram the path comparison of the
undressed factors and projection replacements costs at
most $C\epsilon L^{54}$ by A/curvature (5). Four factors
cost at most $(CL^{12})^4$ and the error needs at most
two extra length powers. The defect after multiplying
by the direct resolvent, including the further path
comparison, is bounded by $C\epsilon L^{68}<1/2$.
Keep the ordered error product. Transport uses physical
images with the **same** displacement in each subtracted
convolution. The lower interval gives invertibility on
both sides of the retained map. This uses the free spectral
calculation including zero momentum, with no statement
that odd links are globally flat.

The oriented quaternionic coefficient is positive and
$$
  \log\lambda_0=\tfrac12{\rm Tr}\log Z,\qquad
  Y=-T A_G H,\qquad (K,T)^t=\Pi R^\dagger Z^{-1}.                    \tag{1}
$$
The trace is extensive. Its diagonal integral against
the contour log has absolute connected sum at a root
$\le C_L$ by the geometric inverse. Group fine sites at
their parent, adding the coarse diagonal once. The same
reasoning gives both matrix sums of $Y$. Smooth link
derivatives through eight insert a fixed number of marked
path positions. In an error power of degree $j$ at most
eight factors lose the half gain, leaving
$C_L(1+j)^8 2^{-(j-8)}$ for $j\ge8$ after paying length
polynomials at smaller rate. The smooth clip has bounded
derivatives at fixed $L$. On protected short hulls it is
inactive. These are estimates on the selected smooth
branch. No derivative through a hard decision is asserted.

## 2. Additive continuation with a fixed output reference

The following calculation works for any width satisfying
(1) with the stated bounds. It needs neither a new
positive Gram with a complex adjoint nor a separate choice
of phase. Put
$$
 F=H+Y,\quad D_*=P_+-1/2,\quad R_z=e^{-zD_*}-1,\quad
 L_z=H R_z F,\qquad S_z=(1+L_z)^{-1}.
$$
The wave of A/integrand 45–58 acts on the **ket** by
$e^{z\dim G_+/2}\bigwedge(1+R_z)$. This applies after
the measured words, with both columns acquiring $e^{z/2}$.
Since $HF=H$, $FH=F$, the occupied projection of the
new frame on $\mathrm{ran}H$ is $1+L_z$ there. On the
complement $1+L_z$ is identity. The oriented wedge and
the graph therefore give
$$
 \begin{aligned}
 F_z&=H+Y_z=(1+R_z)F S_z,\\
 Y_z-Y&=(1-F)R_z F S_z,\\
 \log\lambda_z-\log\lambda_0
       &=z\dim G_+/2+
          \sum_{j\ge1}\frac{(-1)^{j-1}}j{\rm Tr}\,L_z^j .          \tag{2}
 \end{aligned}
$$
The determinant here is for the change of an already
oriented wedge. There is **no** extra half on this
trace series. At real $z$ the branch starts at (1).
This gives its analytic continuation at fixed link data.
For the graph, (2) follows by subtracting $F(1+L_z)$
before multiplying by $S_z$. The ordered secant is
$F_z-F_w=(1-F_w)(R_z-R_w)F S_z$. See [Wave](Wave.lean).

Let $N\ge1$ dominate the two absolute connected matrix
sums of both $H$ and $F$ with length weight at a common
rate, grouping spin-color blocks. Include the ordinary
comparison and cover free matrices. Choose $r_L>0$ with
$N^2(e^{r_L/2}-1)\le1/4$. This works since $D_*$
is site diagonal with eigenvalues $\pm1/2$. The
geometric majorant gives $\|S_z\|\le4/3$ in those sums.
An individual diagonal trace per site costs at most
$12\sum_{j\ge1}(1/4)^j/j$, apart from the explicit
dimension term. In fact subtracting the linear
coefficients
$$
 \dot Y=-(1-F)D_* F,\qquad
 \partial_z\log\lambda|_0
          =\dim G_+/2-{\rm Tr}(H D_* F)                             \tag{3}
$$
leaves $C_L|z|^2$ in either graph sum or per trace
root. Use $\|R_z+zD_*\|\le e^{r_L/2}|z|^2/8$,
then either the geometric tail in the trace or the
ordered remainder $-(1-F)R_z F L_z S_z$. Through eight
derivatives of smooth link data the same orders hold
at smaller rate by the differentiated power estimate
of §1. Counting roots that hit a site costs a length
polynomial by counting endpoints in its read ball.

The formulas are also useful for estimates on the
particular A logarithm labels. If the A implementation
keeps a different expansion at zero, retain it exactly.
In the direct compression the perturbation has two
matrix sums at most $C_L |z|$, since the columns use
$e^{z/2}$ without complex conjugation. Composing with
the original inverse to the retained space on the
right gives a target-space error of size $C'_L |z|$.
Shrink $r_L$ so this too is at most $1/4$. The same
trace series and geometric inverse estimates apply to
that error with the original target-space roots. Thus
(2) does not require changing already separated labels
or claiming equality of two different rooted densities.

## 3. Extracting the stencil

For a diagonal subtract the **A** flat coefficient with
all its original labels and trees. The extensive sum
is exactly the logarithm subtracted in A/reset (7).
The same no-hole determinant of the gauge reference
is added and subtracted with its original chain labels
as in Winding/comparison 81–103. Actual window inverses
are untouched. For the open part at zero wave, the free
graph vanishes for each cover momentum, including zero
by the augmented solve. At first wave order its free
coefficient from (3) is exactly
$$
             \mathcal D(p)=-(1-H(p))P_+H(p).                       \tag{4}
$$
For the linear raw-link subtraction use the A coordinate
path average and spin sign at fixed **cover displacement**
for all pieces there. Keep the alternate endpoint anchors
as in A/wave. Scalar subtractions on short paths and
transported open differences then vanish at the local
identity. Closed winding paths and based full-period
curvatures remain long even for a numerical subtraction.
One never tests a constant fundamental link assignment
on the odd torus as a weak flat field.

Take $z\mathcal D$ on raw coarse links out of the integral,
including the positive missing term on a failed indicator.
For $|z|\le g$ after delay the remaining short smooth
variation has hit $P(g|z|+|z|^2)$, with the same $P$ as
in README. Indeed radial variation of each subtracted
linear term on the protected lift supplies a factor
$C_L(1+b)^C t$ including normalized derivatives. A
positive profile derivative uses one such differential
against its radius. The quadratic terms use §2 directly.
Long terms use $C_L e^{-c_L b}|z|$ with a smaller length
rate. In a failed short test take the wave difference of
the entire bounded compulsory exponential using the
segment between the two waves, losing only a fixed
polynomial per differentiated product after the seed
reserve. No derivative acts on a mask. These are
**individual** bounds before the connected sums.
The scalar flat derivative, including the dimension
term in (3), is extracted once.
