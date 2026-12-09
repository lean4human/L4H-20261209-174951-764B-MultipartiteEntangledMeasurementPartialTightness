# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Partial tightness of Tavakoli et al.’s multipartite entangled-measurement bound

## Original statement

    Let $n,d\ge 2$ and $0\le m\le d^{n-1}$ be integers. All $n$ local systems have the same dimension $d$.
    
    Write $J=(\mathbb Z/d\mathbb Z)^n$. For independent uniform input strings $x,y\in J$, the winning output $C(x,y)\in J$ is defined by
    $$
    C_1(x,y)=\sum_{j=1}^{n}x_j,\qquad C_j(x,y)=y_j-y_1\quad (2\le j\le n),
    $$
    using arithmetic modulo $d$.
    
    A strategy uses a density matrix $\rho$ on $(\mathbb C^d)^{\otimes n}$, so $\rho\succeq 0$ and $\operatorname{tr}(\rho)=1$. For each party $j$ and each pair of its local inputs, choose a unitary $U^{(j)}_{x_j,y_j}$ on $\mathbb C^d$. Write $U_{x,y}=\bigotimes_{j=1}^n U^{(j)}_{x_j,y_j}$. The receiver uses a joint projective measurement $(M_b)_{b\in J}$, with each $M_b=M_b^\dagger=M_b^2$ and $\sum_{b\in J}M_b=I$. An effect $M_b$ is fully separable if it is a finite sum of tensor products of positive semidefinite local operators.
    
    For every such $n,d,m$, does there exist a strategy with exactly $dm$ fully separable effects whose average winning probability attains the bound in Eq. (10) at $k=dm$?
    $$
    \mathcal A_{n,d}
    =\frac{1}{d^{2n}}\sum_{x,y\in J}
     \operatorname{Re}\operatorname{tr}\!\left(U_{x,y}\rho U_{x,y}^{\dagger}M_{C(x,y)}\right)
    =\frac{d^n-dm+m}{d^n}.
    $$

## Source or original work

    Armin Tavakoli, Alastair A. Abbott, Marc-Olivier Renou, Nicolas Gisin, and Nicolas Brunner, Semi-device-independent characterisation of multipartite entangled states and measurements, arXiv:1805.00377v1 (1 May 2018). Appendix C, p. 10, final sentence after Eq. (C3). Result 2 and Eq. (10), p. 4.

## Definitions and assumptions

    Let $n,d\ge 2$ and $0\le m\le d^{n-1}$ be integers. All $n$ local systems have the same dimension $d$.
