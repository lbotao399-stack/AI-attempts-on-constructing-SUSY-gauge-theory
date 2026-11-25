# 2. Supersymmetry, Pure $\mathcal{N}=1$ SYM, and Majorana Pfaffians

*Prerequisite: basic QFT (Dirac spinors, anticommuting fermion fields, Yang–Mills gauge fields).*

## 2.1 What Is Supersymmetry (SUSY)?

In ordinary QFT, symmetries either act on spacetime (translations, rotations, Lorentz boosts) or on internal quantum numbers (like $U(1)$ charge or $SU(2)$ color). **Supersymmetry** is a unique spacetime symmetry whose generators—called **supercharges** $Q_\alpha$—turn bosons into fermions and fermions into bosons:

$$Q \mid \text{boson} \rangle = \mid \text{fermion} \rangle, \qquad Q \mid \text{fermion} \rangle = \mid \text{boson} \rangle.$$

Because $Q_\alpha$ changes spin by $1/2$, it is itself a spinor operator, and it obeys an **anticommutation** relation rather than a commutation relation:

$$\{ Q_\alpha, \bar{Q}_{\dot{\beta}} \} = 2 (\sigma^\mu)_{\alpha\dot{\beta}} P_\mu,$$

where $P_\mu$ is the 4-momentum operator (the generator of spacetime translations). In a very real sense, **supersymmetry is the square root of spacetime translations**: doing two SUSY transformations in a row shifts you in spacetime!

The number $\mathcal{N}$ counts how many independent copies of these spinor supercharges the theory has:
- **$\mathcal{N}=1$** (minimal supersymmetry in 4D): 4 real supercharge components (one 4-component Majorana spinor). This is the main target of this repository (`n1/`).
- **$\mathcal{N}=4$** (maximal supersymmetry in 4D): 16 real supercharge components. Studied in `n4/`.
- **MSSM** (Minimal Supersymmetric Standard Model): $\mathcal{N}=1$ SUSY applied to the Standard Model particles (quarks, leptons, Higgs, gauge bosons, and their superpartners). Studied in `mssm/`.

---

## 2.2 What Is Pure 4D $\mathcal{N}=1$ $SU(2)$ Super-Yang–Mills?

If you want the simplest possible interacting supersymmetric gauge theory in 4D, you strip away all matter fields (no quarks, no Higgs) and keep just **two** ingredients:

1. **The $SU(2)$ gauge field (gluons) $A_\mu^a$ ($a = 1, 2, 3$):** a massless spin-1 boson with 2 physical helicity states per color.
2. **Its superpartner, the gluino $\lambda^a$ ($a = 1, 2, 3$):** a single massless spin-$1/2$ **Majorana fermion** in the **adjoint representation** of $SU(2)$ (meaning it carries the same 3 color indices as the gluon, so it transforms as $\lambda \mapsto \Omega \lambda \Omega^{-1}$).

Why *Majorana*? A Dirac fermion has 4 real degrees of freedom (particle + antiparticle, each with 2 helicities). A **Majorana** fermion is its own antiparticle, cutting the degrees of freedom in half to **2 physical helicity states per color**—matching the 2 helicity states of the gluon!

In the continuum, the Euclidean action looks remarkably simple:

$$S_{\text{SYM}} = \int d^4x \left[ \frac{1}{4g^2} F_{\mu\nu}^a F^{\mu\nu, a} + \frac{1}{2} \lambda^{a T} C \not{D} \lambda^a \right],$$

where $C$ is the charge-conjugation matrix and $\not{D} = \gamma^\mu D_\mu$ is the covariant Dirac operator in the adjoint representation. Even without adding any scalar fields, this simple Lagrangian is automatically invariant under $\mathcal{N}=1$ supersymmetry (up to a total derivative) as long as the gluino is **massless**.

---

## 2.3 Integrating Out a Single Majorana Fermion: Enter the Pfaffian

In a standard QFT path integral with a **Dirac** fermion ($\psi$ and independent $\bar{\psi}$), integrating out the Grassmann (anticommuting) variables gives a **determinant**:

$$\int \mathcal{D}\bar{\psi}\,\mathcal{D}\psi \, \exp\!\big(-\bar{\psi} D \psi\big) = \det(D).$$

For a single **Majorana** fermion, there is no independent $\bar{\lambda}$; the action is $\frac{1}{2} \lambda^T M \lambda$ where $M = C D$ is an **antisymmetric** matrix ($M^T = -M$). Integrating out a single set of Grassmann variables gives the **Pfaffian** of $M$:

$$\int \mathcal{D}\lambda \, \exp\!\left(-\frac{1}{2} \lambda^T M \lambda\right) = \operatorname{Pf}(M), \qquad \text{with } \big[\operatorname{Pf}(M)\big]^2 = \det(M).$$

Two subtleties of the Pfaffian show up constantly in this repository:

1. **The sign problem (Pfaffian positivity):** Since $\operatorname{Pf}(M)$ is a square root of $\det(M)$, its sign (or phase) can fluctuate as you change the gauge field $U$. If $\operatorname{Pf}(M)$ is not positive, you lose the probabilistic interpretation of the Euclidean path integral. Fortunately, for an $SU(2)$ adjoint Majorana fermion, $\det(M) \ge 0$ and $\operatorname{Pf}(M)$ is real—and with careful lattice formulations, its sign can be controlled or tracked!
2. **Zero modes and "saturated sectors":** What if the Dirac operator $D$ has exact **zero modes** ($D \lambda_0 = 0$) in a gauge background with nonzero topological charge (an instanton)? Because Grassmann integration obeys $\int d\theta = 0$ and $\int d\theta \, \theta = 1$, any missing Grassmann variable makes the bare Pfaffian **identically zero**! To get a nonzero integral in a sector with $k$ zero modes, you must insert $k$ gluino fields (for example, gluino bilinears $\lambda^T C \lambda$) into the path integral to "soak up" (saturate) those zero modes.

---

## 2.4 Chiral Symmetry, Anomalies, and the Gluino Condensate

In classical massless $\mathcal{N}=1$ SYM, you can rotate the left- and right-handed components of the gluino by opposite phases (an axial $U(1)_R$ symmetry). In the quantum theory, the **axial anomaly** breaks $U(1)_R$ down to a discrete subgroup $\mathbb{Z}_{2 N_c}$—for $SU(2)$, that is $\mathbb{Z}_4$.

In turn, non-perturbative dynamics (instantons / fractional instantons) are expected to generate a nonzero **gluino condensate** $\langle \lambda \lambda \rangle \ne 0$, spontaneously breaking $\mathbb{Z}_4 \to \mathbb{Z}_2$ and giving two degenerate vacua. That is why many files in `n1/` carefully study **opposite-chirality gluino mass correlations**, **topological charge sectors**, and **twisted small-volume boxes** (like Anber–Poppitz)!

---

**Previous:** [← 1. From QFT Path Integrals to Lattice Gauge Theory](01-lattice-gauge-theory.md) · **Next:** [3. Why Lattice SUSY Is Hard & How This Project Attacks It →](03-why-lattice-susy-is-hard.md)
