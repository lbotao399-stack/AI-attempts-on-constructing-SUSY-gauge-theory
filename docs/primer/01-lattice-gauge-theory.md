# 1. From QFT Path Integrals to Lattice Gauge Theory

*Prerequisite: undergraduate quantum mechanics (path integrals, operators) and basic QFT (Lagrangians, gauge symmetry in QED or Yang–Mills).*

If you have taken a first course in QFT, you are used to computing scattering amplitudes with Feynman diagrams: expand in a small coupling $g$, draw loops, regulate ultraviolet (UV) divergences with dimensional regularization or a momentum cutoff, and renormalize.

That perturbative toolkit is great for QED and high-energy QCD, but it **breaks down** when a gauge theory becomes strongly coupled at low energies—which is exactly where confinement, mass gaps, and chiral symmetry breaking live. Even more fundamentally, a perturbative series is only an *asymptotic* expansion; it does not actually prove that a non-perturbative 4D quantum field theory exists as a mathematically well-defined object.

**Lattice gauge theory** solves this by replacing continuous spacetime with a finite 4D grid of points, turning the infinite-dimensional path integral into a well-defined, finite-dimensional integral—and then carefully taking the grid spacing $a \to 0$.

---

## 1.1 Euclidean Spacetime: Turning Oscillations into Probabilities

In ordinary Minkowski spacetime, the path integral weight is $e^{i S[\phi]}$, which oscillates wildly and is notoriously hard to define rigorously as a measure. By performing a **Wick rotation** ($t \to -i\tau$, where $\tau$ is Euclidean time), the weight becomes:

$$e^{i S_{\text{Mink}}} \longrightarrow e^{-S_E[\phi]}.$$

Now $e^{-S_E[\phi]} \ge 0$ behaves like a **Boltzmann probability weight** in classical statistical mechanics! Expectation values of observables $\mathcal{O}$ become literal probability averages:

$$\langle \mathcal{O} \rangle = \frac{1}{Z} \int \mathcal{D}\phi \, \mathcal{O}[\phi] \, e^{-S_E[\phi]}, \qquad Z = \int \mathcal{D}\phi \, e^{-S_E[\phi]}.$$

In this repository, we put the theory on a finite 4D **periodic box (a 4-torus $T^4$)** of physical side length $\ell$, divided into $N$ grid points per direction. The lattice spacing is therefore:

$$a = \frac{\ell}{N}, \qquad \text{total number of sites } V = N^4.$$

---

## 1.2 Why Gauge Fields Live on *Links*, Not Sites

In continuum Yang–Mills theory (here with gauge group $SU(2)$, the non-Abelian cousin of QED's $U(1)$), the gauge potential $A_\mu(x)$ is a matrix-valued vector field that tells you how to compare internal "color" directions at two nearby spacetime points.

On a discrete lattice, derivatives become finite differences, and comparing a matter field at site $x$ with one at the neighboring site $x + a\hat{\mu}$ requires a **parallel transporter**—a group element $U_\mu(x) \in SU(2)$ living on the directed **link** from $x$ to $x + a\hat{\mu}$:

$$U_\mu(x) \approx \exp\!\big(i a g A_\mu(x)\big) \in SU(2).$$

Under a local gauge transformation $\Omega(x) \in SU(2)$ at each lattice site, a link transforms cleanly as:

$$U_\mu(x) \longmapsto \Omega(x) \, U_\mu(x) \, \Omega(x + a\hat{\mu})^{-1}.$$

Why is this so nice? Because you don't need to fix a gauge to define the path integral! Since $SU(2)$ is a compact group (topologically a 3-sphere $S^3$), each link has a unique, finite, gauge-invariant integration measure called the **Haar measure** $dU_\mu(x)$ (normalized so $\int_{SU(2)} dU = 1$). The entire gauge path integral is just a product of compact integrals over all $4N^4$ links.

---

## 1.3 Plaquettes, Curvature, and the Wilson Action

How do you build a gauge-invariant action out of link variables? Multiply links around a **closed loop** and take the trace! The smallest closed loop on a hypercubic lattice is a $1 \times 1$ square called a **plaquette**, $P_{\mu\nu}(x)$:

$$U_{\mu\nu}(x) = U_\mu(x) \, U_\nu(x + a\hat{\mu}) \, U_\mu(x + a\hat{\nu})^{-1} \, U_\nu(x)^{-1}.$$

In the limit of small lattice spacing $a$, the Baker–Campbell–Hausdorff formula gives:

$$U_{\mu\nu}(x) = \exp\!\big(i a^2 g F_{\mu\nu}(x) + O(a^3)\big),$$

where $F_{\mu\nu}$ is the familiar Yang–Mills field-strength tensor! Taking the trace gives the classic **Wilson plaquette action**:

$$S_W[U] = \frac{1}{g^2} \sum_{x, \, \mu < \nu} \operatorname{Re}\operatorname{Tr}\!\big(\mathbf{1} - U_{\mu\nu}(x)\big) \;\xrightarrow{\;a \to 0\;}\; \frac{1}{4} \int d^4x \, \operatorname{Tr}(F_{\mu\nu} F^{\mu\nu}).$$

Notice that when $U_{\mu\nu}(x) = \mathbf{1}$ everywhere, the field is **flat** (zero curvature, zero action). However, on a periodic torus $T^4$, a flat field does not have to be trivial: links can still wrap around the periodic directions with non-trivial **holonomies** (Wilson loops winding around the torus). You will see "flat holonomies" appear often in this repository because they are the lowest-action configurations around which weak-coupling expansions are built.

---

## 1.4 Admissibility and Rough Fields

On a lattice, a link matrix $U_\mu(x)$ can fluctuate wildly from site to site, making some plaquettes far from the identity $\mathbf{1}$. These wild configurations are called **rough fields**.

Sometimes, to define topological charge or chiral Dirac operators cleanly on the lattice, physicists impose an **admissibility condition**: restricting the integral to link configurations where every plaquette is close enough to $\mathbf{1}$, i.e. $\|\mathbf{1} - U_{\mu\nu}(x)\| < \varepsilon$. In this repository:
- The **Native** route uses *fundamental-admissible* links so that a smooth-like gauge connection can be reconstructed inside every lattice cell.
- The **Wilson–Majorana** route integrates over all links with the standard Wilson action and separates the integral into a "good-field" (smooth/small-plaquette) region and a "rough-field" (compact complement) region.

---

## 1.5 Taking the Continuum Limit ($a \to 0$)

To recover real 4D continuum physics from a lattice of size $N$, you cannot just send $N \to \infty$ at fixed bare coupling $g$. Because Yang–Mills theory is **asymptotically free**, the bare coupling $g$ at the lattice cutoff scale $a = \ell/N$ must shrink logarithmically as $N$ grows:

$$\frac{1}{g^2} \sim \frac{\beta_0}{8\pi^2} \log N \quad \Longleftrightarrow \quad g^2 \sim \frac{K}{\log N}.$$

That is why so many theorems in the `README.md` are stated "on the logarithmic trajectory $g^2 = K/\log N$"—that is the exact scaling window where physical distances stay finite while the lattice spacing goes to zero!

---

**Next:** [2. Supersymmetry, Pure $\mathcal{N}=1$ SYM, and Majorana Pfaffians →](02-supersymmetry-and-gluinos.md)
