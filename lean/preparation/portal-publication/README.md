# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Largest quantum Dobrushin coefficient over a fixed classical channel

## Original statement

    For each pair of real numbers $a,f\in[0,1]$, let $\mathcal Q_{\mathbb C}(a,f)$ be the set of complex qubit channels $Q$ for which $Q(E_{00})$ and $Q(E_{11})$ have diagonals $(a,1-a)$ and $(f,1-f)$, respectively. Here $E_{ii}$ projects onto the $i$th standard basis vector. With the output labels used in Section Three point Three, the corresponding classical transition matrix has rows $(1-a,a)$ and $(1-f,f)$.
    
    For each $Q$, define its trace-distance contraction coefficient by
    $$
    \eta^{\mathrm{Tr}}(Q)=\sup_{\rho\ne\sigma}
    \frac{\lVert Q(\rho)-Q(\sigma)\rVert_1}{\lVert\rho-\sigma\rVert_1},
    $$
    where $\rho$ and $\sigma$ range over qubit density states.
    
    Lovas and Andai ask for the supremum of this coefficient over a fixed classical channel. Establish the value suggested by their construction in Theorem Five for every pair of parameters above.
    $$
    \sup_{Q\in\mathcal Q_{\mathbb C}(a,f)}\eta^{\mathrm{Tr}}(Q)
    =\sqrt{(1-a)f}+\sqrt{a(1-f)}.
    $$

## Source or original work

    Attila Lovas and Attila Andai, Volume of the space of qubit channels and some new results about the distribution of the quantum Dobrushin coefficient, arXiv:1607.01215v1, 2016. Section Three point Three, first question on page sixteen. Theorem Five and Corollary Two on page seventeen give the construction and the unital case. See the introduction on page two for the coefficient and Equation Two on page six for the channel parameters.

## Definitions and assumptions

    A qubit density state is a complex positive semidefinite $2\times 2$ matrix of trace one. A complex qubit channel is a completely positive trace-preserving linear map on complex $2\times 2$ matrices. The Choi matrix may be singular, and both endpoints of $[0,1]$ are included for each parameter. The trace norm is $\lVert X\rVert_1=\operatorname{Tr}\sqrt{X^\dagger X}$. The factor $1/2$ in trace distance cancels in the ratio.
