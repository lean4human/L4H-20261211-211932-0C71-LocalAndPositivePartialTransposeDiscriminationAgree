# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do local and positive-partial-transpose measurements distinguish every uniform LDOI basis equally well?

## Original statement

    For every integer $n\ge 2$ and every orthonormal basis $\{\psi_\ell:\ell\in L\}$ of $\mathbb C^n\otimes\mathbb C^n$ consisting of locally diagonal orthogonally invariant (LDOI) pure states, give each of the $n^2$ labels in $L$ prior probability $1/n^2$. Write this ensemble as $\mathcal E$. Does the supremum of the average success probability over local operations and classical communication (LOCC) equal the optimum over positive-partial-transpose (PPT) measurements for every such ensemble?
    $$\operatorname{opt}_{\mathrm{LOCC}}(\mathcal E)=\operatorname{opt}_{\mathrm{PPT}}(\mathcal E).$$

## Source or original work

    Nathaniel Johnston and Vincent Russo, Distinguishability of locally diagonal orthogonally invariant quantum states, arXiv 2604.12808v1, April 2026. Section Four, first open question in the conclusion, page twenty. See also the discussion before Corollary Sixteen on page seventeen.

## Definitions and assumptions

    Write $\rho_\ell=|\psi_\ell\rangle\langle\psi_\ell|$. In the computational basis, LDOI means that $(D\otimes D)\rho_\ell(D\otimes D)=\rho_\ell$ for every diagonal sign matrix $D$ with diagonal entries in $\{-1,1\}$. Equivalently, the matrix of each $\rho_\ell$ vanishes between the diagonal subspace spanned by the vectors $|i,i\rangle$ and the two-dimensional subspaces spanned by $|i,j\rangle,|j,i\rangle$ for $i<j$, and between distinct such two-dimensional subspaces.
    
    A measurement has one outcome per guess $\ell\in L$, with positive semidefinite effects $M_\ell$ summing to the identity. Its average probability of a correct guess is
    $$\frac{1}{n^2}\sum_{\ell\in L}\langle\psi_\ell,M_\ell\psi_\ell\rangle.$$
    The PPT class additionally requires $M_\ell^{T_A}\succeq 0$ for every $\ell$, where $T_A$ transposes the first subsystem in the computational basis. The PPT optimum is attained. LOCC uses local quantum operations with arbitrary rounds of classical communication. The same LOCC supremum can be taken over finite-round protocols, by the LOCC closure inclusions and continuity of the objective.
